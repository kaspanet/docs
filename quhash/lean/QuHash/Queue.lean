import Init

namespace QuHash

/-- A plus event inserts its key and a minus event deletes it. -/
structure Event (α : Type) where
  key : α
  plus : Bool
  deriving Repr, DecidableEq

variable {α : Type} [DecidableEq α]

/-- The successive signs of a single key, in queue order. -/
def signs : List (Event α) → α → List Bool
  | [], _ => []
  | e :: q, x => if e.key = x then e.plus :: signs q x else signs q x

@[simp] theorem signs_append (q r : List (Event α)) (x : α) :
    signs (q ++ r) x = signs q x ++ signs r x := by
  induction q with
  | nil => rfl
  | cons e q ih =>
    by_cases h : e.key = x <;> simp [signs, h, ih]

theorem signs_isEmpty_iff (q : List (Event α)) (x : α) :
    (signs q x).isEmpty = true ↔ x ∉ q.map Event.key := by
  induction q with
  | nil => simp [signs]
  | cons e q ih =>
    by_cases h : e.key = x
    · simp [signs, h]
    · simp [signs, h, Ne.symm h, ih]

/-- The running membership bit is overwritten by each successive sign. -/
def lastBit (s : List Bool) (initial : Bool) : Bool :=
  s.foldl (fun _ b => b) initial

def live (q : List (Event α)) (x : α) : Bool := lastBit (signs q x) false

theorem live_of_absent {q : List (Event α)} {x : α} (hx : x ∉ q.map Event.key) :
    live q x = false := by
  have hs := (signs_isEmpty_iff q x).mpr hx
  cases h : signs q x with
  | nil => simp [live, h, lastBit]
  | cons b bs => simp [h] at hs

theorem live_cons (e : Event α) (q : List (Event α)) (x : α) :
    live (e :: q) x =
      if e.key = x ∧ x ∉ q.map Event.key then e.plus else live q x := by
  by_cases hx : e.key = x
  · subst x
    have hs := signs_isEmpty_iff q e.key
    cases he : signs q e.key with
    | nil =>
      have hn := hs.mp (by simp [he])
      simp [live, signs, lastBit, he, hn]
    | cons b bs =>
      have hn : ¬ e.key ∉ q.map Event.key := fun hm => by
        have := hs.mpr hm
        simp [he] at this
      rw [if_neg (fun h => hn h.2)]
      simp [live, signs, lastBit, he]
  · simp [live, signs, hx]

/-- Every sign must differ from the preceding sign, if there was one. -/
def alternates : Option Bool → List Bool → Prop
  | _, [] => True
  | prev, b :: bs => prev ≠ some b ∧ alternates (some b) bs

def valid (q : List (Event α)) : Prop := ∀ x, alternates none (signs q x)

/-- One pass over the queue with a last-sign dictionary. Missing entries have
value `none`. Each iteration reads and writes at most one dictionary entry. -/
def checkFrom (last : α → Option Bool) : List (Event α) → Bool
  | [] => true
  | e :: q =>
    if last e.key = some e.plus then false
    else checkFrom (fun x => if e.key = x then some e.plus else last x) q

def checkValid (q : List (Event α)) : Bool := checkFrom (fun _ => none) q

theorem checkFrom_iff (q : List (Event α)) (last : α → Option Bool) :
    checkFrom last q = true ↔ ∀ x, alternates (last x) (signs q x) := by
  induction q generalizing last with
  | nil => simp [checkFrom, signs, alternates]
  | cons e q ih =>
    constructor
    · intro h x
      simp only [checkFrom] at h
      split at h
      · contradiction
      · rename_i hn
        have hr := (ih _).mp h x
        by_cases hx : e.key = x
        · subst x
          simpa [signs, alternates, hn] using hr
        · simpa [signs, hx] using hr
    · intro h
      have hh := h e.key
      simp only [signs] at hh
      simp only [checkFrom, if_neg hh.1]
      apply (ih _).mpr
      intro x
      by_cases hx : e.key = x
      · subst x
        simpa using hh.2
      · simpa [signs, hx] using h x

@[simp] theorem checkValid_iff (q : List (Event α)) : checkValid q = true ↔ valid q :=
  checkFrom_iff q _

def legal (q : List (Event α)) (e : Event α) : Prop := live q e.key = !e.plus

/-- The mathematical contents of the minus-count dictionary. -/
def minusCount (q : List (Event α)) (x : α) : Nat := (signs q x).count false

def scan : List (Event α) → List (Event α)
  | [] => []
  | e :: q => if e.plus && (minusCount q e.key == 0) then q ++ [e] else q

def sweep : Nat → List (Event α) → List (Event α)
  | 0, q => q
  | k+1, q => sweep k (scan q)

@[simp] def updateWithBudget (budget : Nat) (q : List (Event α)) (e : Event α) : List (Event α) :=
  if e.plus then q ++ [e] else sweep (min budget (q ++ [e]).length) (q ++ [e])

def update (q : List (Event α)) (e : Event α) : List (Event α) :=
  updateWithBudget 6 q e

theorem valid_empty : valid ([] : List (Event α)) := fun _ => trivial

private theorem alternates_forget {p : Option Bool} {s : List Bool}
    (h : alternates p s) : alternates none s := by
  cases s with
  | nil => trivial
  | cons b bs => exact ⟨by simp, h.2⟩

theorem valid_tail {e : Event α} {q : List (Event α)} (h : valid (e :: q)) :
    valid q := by
  intro x
  have hx := h x
  by_cases he : e.key = x
  · simp only [signs, if_pos he, alternates] at hx
    exact alternates_forget hx.2
  · simpa only [signs, if_neg he] using hx

private theorem alternates_snoc (s : List Bool) (p : Option Bool) (b : Bool)
    (h : alternates p s) (hb : lastBit s (p.getD false) = !b) :
    alternates p (s ++ [b]) := by
  induction s generalizing p with
  | nil =>
    cases p with
    | none => simp [alternates]
    | some a =>
      cases a <;> cases b <;> simp_all [alternates, lastBit]
  | cons a s ih => exact ⟨h.1, ih (some a) h.2 hb⟩

theorem append_valid {q : List (Event α)} {e : Event α} (hq : valid q)
    (he : legal q e) : valid (q ++ [e]) := by
  intro x
  by_cases hx : e.key = x
  · subst x
    simpa [signs] using
      (alternates_snoc (signs q e.key) none e.plus (hq e.key) he)
  · simpa [signs, hx] using hq x

theorem append_live (q : List (Event α)) (e : Event α) (x : α) :
    live (q ++ [e]) x = if e.key = x then e.plus else live q x := by
  by_cases hx : e.key = x <;> simp [live, lastBit, signs, hx, List.foldl_append]

private theorem alternates_prefix (s r : List Bool) (p : Option Bool)
    (h : alternates p (s ++ r)) : alternates p s := by
  induction s generalizing p with
  | nil => trivial
  | cons b s ih => exact ⟨h.1, ih (some b) h.2⟩

theorem valid_prefix {q r : List (Event α)} (validQueue : valid (q ++ r)) : valid q := by
  intro x
  exact alternates_prefix _ (signs r x) _ (by simpa only [signs_append] using validQueue x)

private theorem absent_before_plus (p : Option Bool) (s : List Bool)
    (h : alternates p (s ++ [true])) : lastBit s (p.getD false) = false := by
  induction s generalizing p with
  | nil => cases p with
    | none => rfl
    | some b => cases b <;> simp_all [alternates, lastBit]
  | cons b s ih => exact ih (some b) h.2

theorem legal_plus_of_valid_append {q : List (Event α)} {e : Event α}
    (h : valid (q ++ [e])) (plus : e.plus = true) : legal q e := by
  have alternating := h e.key
  simp only [signs_append, signs, if_pos rfl, plus] at alternating
  simpa [legal, live, plus] using absent_before_plus none _ alternating

/-- In a valid queue, a head plus with no pending minus is the sole occurrence
of its key. This justifies the dictionary-based decision to rotate it. -/
theorem keep_head_iff {e : Event α} {q : List (Event α)} (hq : valid (e :: q)) :
    (e.plus && (minusCount q e.key == 0)) = (e.plus && (signs q e.key).isEmpty) := by
  have h := hq e.key
  simp only [signs] at h
  rcases h with ⟨_, h⟩
  cases hp : e.plus with
  | false => simp
  | true =>
    simp only [hp] at h
    cases hs : signs q e.key with
    | nil => simp [minusCount, hs]
    | cons b bs =>
      rw [hs] at h
      cases b with
      | false => simp [minusCount, hs]
      | true => exact False.elim (h.1 rfl)

theorem scan_valid {q : List (Event α)} (hq : valid q) : valid (scan q) := by
  cases q with
  | nil => exact hq
  | cons e q =>
    simp only [scan, keep_head_iff hq]
    split
    · rename_i h
      apply append_valid (valid_tail hq)
      cases hp : e.plus with
      | false => simp [hp] at h
      | true =>
        cases he : signs q e.key with
        | nil => simp [legal, live, lastBit, he, hp]
        | cons b bs => simp [he, hp] at h
    · exact valid_tail hq

theorem scan_live {q : List (Event α)} (hq : valid q) (x : α) :
    live (scan q) x = live q x := by
  cases q with
  | nil => rfl
  | cons e q =>
    simp only [scan, keep_head_iff hq]
    by_cases hx : e.key = x
    · subst x
      cases hp : e.plus <;> cases hs : signs q e.key <;>
        simp [hp, hs, live, lastBit, signs]
    · split
      · simp [hx, live, signs]
      · simp [live, signs, hx]

theorem sweep_valid (k : Nat) {q : List (Event α)} (hq : valid q) : valid (sweep k q) := by
  induction k generalizing q with
  | zero => exact hq
  | succ k ih => exact ih (scan_valid hq)

theorem sweep_live (k : Nat) {q : List (Event α)} (hq : valid q) (x : α) :
    live (sweep k q) x = live q x := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => exact (ih (scan_valid hq)).trans (scan_live hq x)

theorem updateWithBudget_valid (budget : Nat) {q : List (Event α)} {e : Event α}
    (hq : valid q) (he : legal q e) : valid (updateWithBudget budget q e) := by
  unfold updateWithBudget
  split
  · exact append_valid hq he
  · exact sweep_valid _ (append_valid hq he)

theorem updateWithBudget_live (budget : Nat) {q : List (Event α)} {e : Event α}
    (hq : valid q) (he : legal q e) (x : α) :
    live (updateWithBudget budget q e) x = if e.key = x then e.plus else live q x := by
  unfold updateWithBudget
  split
  · exact append_live q e x
  · rw [sweep_live _ (append_valid hq he), append_live]

theorem update_valid {q : List (Event α)} {e : Event α} (hq : valid q)
    (he : legal q e) : valid (update q e) :=
  updateWithBudget_valid 6 hq he

theorem update_live {q : List (Event α)} {e : Event α} (hq : valid q)
    (he : legal q e) (x : α) :
    live (update q e) x = if e.key = x then e.plus else live q x :=
  updateWithBudget_live 6 hq he x

theorem minusCount_append_event (q : List (Event α)) (e : Event α) (x : α) :
    minusCount (q ++ [e]) x =
      minusCount q x + (if e.key = x ∧ e.plus = false then 1 else 0) := by
  by_cases hx : e.key = x <;> cases hp : e.plus <;>
    simp [minusCount, signs, hx, hp]

/-- Popping a minus removes precisely one count at its key. -/
theorem minusCount_cons (e : Event α) (q : List (Event α)) (x : α) :
    minusCount (e :: q) x =
      minusCount q x + (if e.key = x ∧ e.plus = false then 1 else 0) := by
  by_cases hx : e.key = x <;> cases hp : e.plus <;>
    simp [minusCount, signs, hx, hp]

end QuHash
