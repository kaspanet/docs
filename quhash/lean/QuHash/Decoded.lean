import QuHash.Tags

namespace QuHash.Bridge

variable {α : Type} [DecidableEq α]

/-- The distinct keys counted by the FIFO space bound are precisely the set
obtained by replaying the last retained sign for each key. -/
theorem mem_keys_iff (q : List (Event α)) (x : α) : x ∈ keys q ↔ live q x = true := by
  induction q with
  | nil => simp [keys, tags, live, signs, lastBit]
  | cons e q ih =>
    rw [live_cons]
    by_cases hx : e.key = x
    · subst x
      by_cases hm : e.key ∈ q.map Event.key
      · simpa [keys, tags, mark, hm] using ih
      · have hLive := live_of_absent hm
        cases hp : e.plus <;> simp_all [keys, tags, mark]
    · by_cases hm : e.key ∈ q.map Event.key <;> cases hp : e.plus <;>
        simp_all [keys, tags, mark, Ne.symm hx]

private theorem nodup_length_bound (xs ys : List α) (hu : xs.Nodup)
    (hs : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hu'⟩ := List.nodup_cons.mp hu
    have hm : a ∈ ys := hs (List.mem_cons_self ..)
    have keep : xs ⊆ ys.erase a := by
      intro x hx
      have hn : x ≠ a := fun h => ha (h ▸ hx)
      exact (List.mem_erase_of_ne hn).mpr (hs (List.mem_cons_of_mem _ hx))
    have rest := ih (ys.erase a) hu' keep
    have pos := List.length_pos_of_mem hm
    rw [List.length_erase_of_mem hm] at rest
    simp only [List.length_cons]
    omega

/-- Counting distinct surviving keys cannot exceed the finite key universe. -/
theorem size_le_domain (d : Nat) (q : List (Event (Fin d))) : size q ≤ d := by
  have allKeys : keys q ⊆ List.finRange d := by
    intro x _
    exact List.mem_ofFn.mpr ⟨x, rfl⟩
  simpa [size] using nodup_length_bound (keys q) (List.finRange d) (keys_nodup q) allKeys

theorem size_le_bits (bits : Nat) (q : List (Event (BitVec bits))) : size q ≤ 2^bits := by
  have allKeys : keys q ⊆ (List.finRange (2^bits)).map BitVec.ofFin := by
    intro x _
    exact List.mem_map.mpr ⟨x.toFin, List.mem_ofFn.mpr ⟨x.toFin, rfl⟩, rfl⟩
  simpa [size] using nodup_length_bound (keys q) _ (keys_nodup q) allKeys

end QuHash.Bridge
