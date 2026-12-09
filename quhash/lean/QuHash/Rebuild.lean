import QuHash.Decoded

namespace QuHash.Bridge

variable {α : Type} [DecidableEq α]

private theorem live_after_clear (ts : List (Option α)) (x : α) :
    (ts.map (clear x)).filterMap id = (ts.filterMap id).filter (fun a => a != x) := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    cases a with
    | none => simp [clear, ih]
    | some a =>
      by_cases h : a = x <;> simp [clear, h, ih]

theorem keys_append_event (q : List (Event α)) (e : Event α) :
    keys (q ++ [e]) =
      (keys q).filter (fun x => x != e.key) ++ (if e.plus then [e.key] else []) := by
  unfold keys
  rw [tags_append, List.filterMap_append, live_after_clear]
  cases h : e.plus <;> simp [fresh, h]

private theorem filter_ne_length (xs : List α) (x : α) (hx : xs.Nodup) :
    (xs.filter (fun a => a != x)).length + (if x ∈ xs then 1 else 0) = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp hx
    have hr := ih ht
    by_cases he : a = x
    · subst a
      simpa [ha] using congrArg (fun n : Nat => n + 1) hr
    · by_cases hm : x ∈ xs <;> simp_all [Ne.symm he] <;> omega

/-- The live-key counter changes only at the newly appended event's key.
An initial minus is legal to encounter when importing a suffix. -/
theorem size_append_event (q : List (Event α)) (e : Event α) :
    size (q ++ [e]) = (size q - (if live q e.key then 1 else 0)) +
      (if e.plus then 1 else 0) := by
  have h := filter_ne_length (keys q) e.key (keys_nodup q)
  simp only [mem_keys_iff] at h
  unfold size
  rw [keys_append_event, List.length_append]
  cases hl : live q e.key <;> cases hp : e.plus <;> simp_all <;> omega

/-- The last retained sign for a key. Both absent and last-minus keys decode
to false, but they have different earlier-sign checks during import. -/
def lastSeen (q : List (Event α)) (x : α) : Option Bool :=
  if x ∈ q.map Event.key then some (live q x) else none

theorem lastSeen_is_live (q : List (Event α)) (x : α) :
    lastSeen q x = some true ↔ live q x = true := by
  by_cases h : x ∈ q.map Event.key
  · simp [lastSeen, h]
  · simp [lastSeen, h, live_of_absent h]

theorem lastSeen_append_event (q : List (Event α)) (e : Event α) (x : α) :
    lastSeen (q ++ [e]) x = if e.key = x then some e.plus else lastSeen q x := by
  by_cases he : e.key = x
  · subst x
    simp [lastSeen, append_live]
  · simp [lastSeen, append_live, he, Ne.symm he]

/-- Import dictionary state. Maps are modeled by their lookup functions. -/
structure ReadIndex (α : Type) where
  last : α → Option Bool
  minus : α → Nat
  size : Nat
  ok : Bool

def emptyIndex : ReadIndex α := ⟨fun _ => none, fun _ => 0, 0, true⟩

def readOne (s : ReadIndex α) (e : Event α) : ReadIndex α :=
  let old := s.last e.key
  { last := fun x => if e.key = x then some e.plus else s.last x
    minus := if e.plus then s.minus else
      let count := s.minus e.key + 1
      fun x => if e.key = x then count else s.minus x
    size := (s.size - (if old = some true then 1 else 0)) + (if e.plus then 1 else 0)
    ok := if old = some e.plus then false else s.ok }

/-- The queue is read once in FIFO order. The previous sign at the event key
determines both the validity check and the change in live-set cardinality. -/
def rebuild (q : List (Event α)) : ReadIndex α := q.foldl readOne emptyIndex

private structure Describes (q : List (Event α)) (s : ReadIndex α) : Prop where
  last : ∀ x, s.last x = lastSeen q x
  minus : ∀ x, s.minus x = minusCount q x
  size : s.size = Bridge.size q

private theorem describes_step {q : List (Event α)} {s : ReadIndex α}
    (h : Describes q s) (e : Event α) : Describes (q ++ [e]) (readOne s e) := by
  constructor
  · intro x
    simp only [readOne, h.last, lastSeen_append_event]
  · intro x
    by_cases same : e.key = x <;> cases plus : e.plus <;>
      simp [readOne, h.minus, minusCount_append_event, same, plus]
  · simp only [readOne, h.size, h.last, lastSeen_is_live, size_append_event]

private theorem describes_fold (es : List (Event α)) (q : List (Event α)) (s : ReadIndex α)
    (h : Describes q s) : Describes (q ++ es) (es.foldl readOne s) := by
  induction es generalizing q s with
  | nil => simpa using h
  | cons e es ih =>
    simpa [List.append_assoc] using ih (q ++ [e]) (readOne s e) (describes_step h e)

private theorem describes_rebuild (q : List (Event α)) : Describes q (rebuild q) := by
  have h0 : Describes ([] : List (Event α)) emptyIndex := by
    constructor
    · intro x
      simp [emptyIndex, lastSeen]
    · intro x
      rfl
    · rfl
  simpa [rebuild] using describes_fold q [] emptyIndex h0

theorem rebuild_last (q : List (Event α)) (x : α) :
    (rebuild q).last x = lastSeen q x := (describes_rebuild q).last x

theorem rebuild_minus (q : List (Event α)) (x : α) :
    (rebuild q).minus x = minusCount q x := (describes_rebuild q).minus x

theorem rebuild_size (q : List (Event α)) : (rebuild q).size = size q :=
  (describes_rebuild q).size

private theorem fold_ok (es : List (Event α)) (s : ReadIndex α) :
    (es.foldl readOne s).ok = (s.ok && checkFrom s.last es) := by
  induction es generalizing s with
  | nil => simp [checkFrom]
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    by_cases h : s.last e.key = some e.plus <;> simp [readOne, checkFrom, h]

theorem rebuild_valid (q : List (Event α)) : (rebuild q).ok = true ↔ valid q := by
  simpa [rebuild, fold_ok, emptyIndex, checkValid] using checkValid_iff q

end QuHash.Bridge
