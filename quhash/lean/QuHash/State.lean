import QuHash.Binding
import QuHash.Cost

namespace QuHash.Auth

open QuHash.Binding

variable {α D : Type} [DecidableEq α]

abbrev Hash (α D : Type) := Input D (Event α) → D

/-- The dictionary is modeled extensionally: absent keys have count zero. -/
structure State (α D : Type) where
  head : D
  events : List (Event α)
  tail : D
  length : Nat
  counts : α → Nat

def opening (s : State α D) : Opening D (Event α) := ⟨s.head, s.events⟩

def restore (H : Hash α D) (o : Opening D (Event α)) : State α D :=
  ⟨o.head, o.events, chain H o.head o.events, o.events.length, minusCount o.events⟩

def init (H : Hash α D) : State α D := restore H ⟨H .init, []⟩

def commit (H : Hash α D) (s : State α D) : D := H (.root s.head s.length s.tail)

/-- Each endpoint operation updates one cached endpoint. The removed event is
read from the queue. The operation schedule proves that its pop is well formed. -/
def perform (H : Hash α D) (s : State α D) : Cost.Action α → State α D
  | .append e =>
    ⟨s.head, s.events ++ [e], H (.link s.tail e), s.length + 1, fun x =>
      s.counts x + (if e.key = x ∧ e.plus = false then 1 else 0)⟩
  | .pop _ =>
    match s.events with
    | [] => s
    | e :: q =>
      ⟨H (.link s.head e), q, s.tail, s.length - 1, fun x =>
        s.counts x - (if e.key = x ∧ e.plus = false then 1 else 0)⟩

def step (H : Hash α D) (s : State α D) (e : Event α) : State α D :=
  (Cost.updatePlan s.events e).foldl (perform H) s

@[simp] theorem opening_restore (H : Hash α D) (o : Opening D (Event α)) :
    opening (restore H o) = o := by cases o; rfl

@[simp] theorem commit_restore (H : Hash α D) (o : Opening D (Event α)) :
    commit H (restore H o) = digest H o := rfl

theorem events_perform (H : Hash α D) (s : State α D) (a : Cost.Action α) :
    (perform H s a).events = Cost.runAction s.events a := by
  cases a with
  | append => rfl
  | pop => cases hs : s.events <;> simp [perform, Cost.runAction, hs]

private theorem events_plan (H : Hash α D) (s : State α D) (p : List (Cost.Action α)) :
    (p.foldl (perform H) s).events = Cost.runPlan s.events p := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih =>
    change (p.foldl (perform H) (perform H s a)).events = Cost.runPlan (Cost.runAction s.events a) p
    rw [ih, events_perform]

@[simp] theorem events_step (H : Hash α D) (s : State α D) (e : Event α) :
    (step H s e).events = update s.events e :=
  (events_plan H s _).trans (Cost.runPlan_update _ _)

/-- The execution state's cached tail, length, and dictionary can all be
reconstructed from its opening. -/
def Consistent (H : Hash α D) (s : State α D) : Prop := restore H (opening s) = s

theorem consistent_restore (H : Hash α D) (o : Opening D (Event α)) :
    Consistent H (restore H o) := by simp [Consistent]

theorem consistent_perform (H : Hash α D) {s : State α D}
    (hs : Consistent H s) (a : Cost.Action α) : Consistent H (perform H s a) := by
  have restoreStep : ∀ (h : D) (q : List (Event α)),
      Consistent H (perform H (restore H ⟨h,q⟩) a) := by
    intro h q
    cases a with
    | append e =>
      have cnt : minusCount (q ++ [e]) = fun x =>
          minusCount q x + (if e.key = x ∧ e.plus = false then 1 else 0) :=
        funext (minusCount_append_event q e)
      simp [Consistent, perform, restore, opening, chain, List.foldl_append, cnt]
    | pop _ =>
      cases q with
      | nil => rfl
      | cons e q =>
        have cnt : (fun x => minusCount (e :: q) x -
            (if e.key = x ∧ e.plus = false then 1 else 0)) = minusCount q := by
          funext x
          rw [minusCount_cons]
          omega
        simp [Consistent, perform, restore, opening, chain, cnt]
  have h := restoreStep s.head s.events
  change Consistent H (perform H (restore H (opening s)) a) at h
  rwa [hs] at h

theorem consistent_step (H : Hash α D) {s : State α D} (hs : Consistent H s)
    (e : Event α) : Consistent H (step H s e) := by
  suffices every : ∀ (p : List (Cost.Action α)) (t : State α D), Consistent H t →
      Consistent H (p.foldl (perform H) t) from every _ s hs
  intro p
  induction p with
  | nil => exact fun _ ht => ht
  | cons a p ih => exact fun t ht => ih _ (consistent_perform H ht a)

def editSet (S : α → Bool) (e : Event α) (x : α) : Bool :=
  if e.key = x then e.plus else S x

/-- The independent set specification dictates legality. A history is extended
on the right, exactly as in the paper. -/
inductive History (H : Hash α D) : List (Event α) → State α D → (α → Bool) → Prop where
  | empty : History H [] (init H) (fun _ => false)
  | snoc {edits s S} (prior : History H edits s S) (e : Event α)
      (allowed : S e.key = !e.plus) :
      History H (edits ++ [e]) (step H s e) (editSet S e)

end QuHash.Auth
