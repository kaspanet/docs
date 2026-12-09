import QuHash.Queue

namespace QuHash.Bridge

variable {α : Type} [DecidableEq α]

/-- A retained event carries its key exactly while it represents a live insertion. -/
def mark (e : Event α) (tail : List (Event α)) : Option α :=
  if e.plus = true ∧ e.key ∉ tail.map Event.key then some e.key else none

def tags : List (Event α) → List (Option α)
  | [] => []
  | e :: q => mark e q :: tags q

def keys (q : List (Event α)) : List α := (tags q).filterMap id

def size (q : List (Event α)) : Nat := (keys q).length

@[simp] theorem tags_length (q : List (Event α)) : (tags q).length = q.length := by
  induction q <;> simp_all [tags]

theorem tag_source {x : α} {q : List (Event α)} (h : some x ∈ tags q) :
    x ∈ q.map Event.key := by
  induction q with
  | nil => simp [tags] at h
  | cons e q ih =>
    simp only [tags, List.mem_cons] at h
    rcases h with h | h
    · unfold mark at h
      split at h
      · simp_all
      · contradiction
    · exact List.mem_cons_of_mem _ (ih h)

theorem mem_keys_tag (q : List (Event α)) (x : α) :
    x ∈ keys q ↔ some x ∈ tags q := by
  constructor
  · intro hx
    obtain ⟨t, ht, htx⟩ := List.mem_filterMap.mp hx
    change t = some x at htx
    simpa [htx] using ht
  · intro ht
    exact List.mem_filterMap.mpr ⟨some x, ht, rfl⟩

theorem keys_nodup (q : List (Event α)) : (keys q).Nodup := by
  induction q with
  | nil => simp [keys, tags]
  | cons e q ih =>
    unfold keys at ih ⊢
    simp only [tags]
    by_cases h : e.plus = true ∧ e.key ∉ q.map Event.key
    · simp only [mark, if_pos h, List.filterMap_cons, id_eq, List.nodup_cons]
      exact ⟨fun hx => h.2 (tag_source ((mem_keys_tag q e.key).mp hx)), ih⟩
    · simpa only [mark, if_neg h, List.filterMap_cons, id_eq] using ih

/-- Replacing a formerly live mark when its key reappears. -/
def clear (x : α) (m : Option α) : Option α := if m = some x then none else m

def fresh (e : Event α) : Option α := if e.plus then some e.key else none

theorem tags_append (q : List (Event α)) (e : Event α) :
    tags (q ++ [e]) = (tags q).map (clear e.key) ++ [fresh e] := by
  induction q with
  | nil => cases hp : e.plus <;> simp [tags, mark, fresh, hp]
  | cons f q ih =>
    simp only [List.cons_append, tags, ih, List.map_cons, List.cons.injEq, and_true]
    by_cases h : f.key = e.key <;> by_cases p : f.plus = true <;>
      by_cases a : f.key ∈ q.map Event.key <;> simp_all [mark, clear]

theorem clear_absent (ts : List (Option α)) (x : α) (h : some x ∉ ts) :
    ts.map (clear x) = ts := by
  induction ts with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.mem_cons, not_or] at h
    change clear x v :: vs.map (clear x) = v :: vs
    rw [ih h.2]
    simp [clear, Ne.symm h.1]

theorem one_tag (q : List (Event α)) (x : α) : (tags q).count (some x) ≤ 1 := by
  induction q with
  | nil => simp [tags]
  | cons e q ih =>
    by_cases h : mark e q = some x
    · have absent : x ∉ q.map Event.key := by
        unfold mark at h
        split at h
        · next hm =>
          have key : e.key = x := Option.some.inj h
          simpa [← key] using hm.2
        · contradiction
      have zero : (tags q).count (some x) = 0 :=
        List.count_eq_zero.mpr (fun ht => absent (tag_source ht))
      simp [tags, h, zero]
    · simpa [tags, List.count_cons, h] using ih

theorem entries_partition (ts : List (Option α)) :
    ts.length = (ts.filterMap id).length + ts.count none := by
  induction ts with
  | nil => rfl
  | cons v ts ih =>
    cases v <;> simp_all <;> omega

end QuHash.Bridge
