import Init

namespace QuHash.Bridge

variable {α : Type}

/-- An unmarked live entry carries its key; an obsolete entry is `none`.
Cleanup rotates live entries and discards obsolete ones. -/
def cleanTags : List (Option α) → List (Option α)
  | [] => []
  | none :: ts => ts
  | some x :: ts => ts ++ [some x]

def cleanMany : Nat → List (Option α) → List (Option α)
  | 0, ts => ts
  | k+1, ts => cleanMany k (cleanTags ts)

/-- A complete pass preserves the live entries of the inspected prefix
in order, after the entire uninspected suffix. -/
theorem cleanMany_prefix (front suffix : List (Option α)) :
    cleanMany front.length (front ++ suffix) =
      suffix ++ front.filter Option.isSome := by
  induction front generalizing suffix with
  | nil => simp [cleanMany]
  | cons tag front ih =>
    simp only [List.length_cons, List.cons_append, cleanMany]
    cases tag with
    | none => simpa [cleanTags] using ih suffix
    | some x =>
      simpa [cleanTags, List.append_assoc] using ih (suffix ++ [some x])

/-- Obsolete entries behind the first `m` positions. The first `m` are
the entries from the earlier boundary which have yet to be scanned. -/
def pending [DecidableEq α] (m : Nat) (ts : List (Option α)) : Nat :=
  (ts.drop m).count none

private theorem drop_append_suffix {β : Type} (m : Nat) (xs ys : List β)
    (h : m ≤ xs.length) : (xs ++ ys).drop m = xs.drop m ++ ys := by
  induction m generalizing xs with
  | zero => rfl
  | succ m ih =>
    cases xs with
    | nil => simp at h
    | cons x xs => exact ih xs (by simpa using h)

private theorem one_credit [DecidableEq α] (m : Nat) (ts : List (Option α))
    (h : m ≤ ts.length) :
    m-1 ≤ (cleanTags ts).length ∧ pending (m-1) (cleanTags ts) ≤ pending m ts := by
  cases ts with
  | nil =>
    have hm : m = 0 := by simpa using h
    subst m
    simp [cleanTags, pending]
  | cons tag ts =>
    cases m with
    | zero =>
      cases tag <;> simp [cleanTags, pending]
    | succ m =>
      have hm : m ≤ ts.length := by simpa using h
      cases tag with
      | none => exact ⟨hm, Nat.le_refl _⟩
      | some x =>
        refine ⟨by simp [cleanTags]; omega, ?_⟩
        change ((ts ++ [some x]).drop m).count none ≤ (ts.drop m).count none
        rw [drop_append_suffix m ts _ hm]
        simp

/-- Each scan consumes a previously marked head if any marks remain.
No rotation puts an obsolete entry behind the remaining marks. -/
theorem clean_credit [DecidableEq α] (k m : Nat) (ts : List (Option α))
    (h : m ≤ ts.length) :
    m-k ≤ (cleanMany k ts).length ∧
      pending (m-k) (cleanMany k ts) ≤ pending m ts := by
  induction k generalizing m ts with
  | zero => exact ⟨h, Nat.le_refl _⟩
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := one_credit m ts h
    obtain ⟨h₃, h₄⟩ := ih (m-1) (cleanTags ts) h₁
    have eq : m-(k+1) = (m-1)-k := by omega
    rw [eq]
    exact ⟨h₃, Nat.le_trans h₄ h₂⟩

/-- Cleanup preserves the number of live keys, including when it rotates
a surviving insertion to the tail. -/
theorem clean_size (k : Nat) (ts : List (Option α)) :
    ((cleanMany k ts).filterMap id).length = (ts.filterMap id).length := by
  induction k generalizing ts with
  | zero => rfl
  | succ k ih =>
    rw [cleanMany, ih]
    cases ts with
    | nil => rfl
    | cons tag ts => cases tag <;> simp [cleanTags, List.filterMap_append]

end QuHash.Bridge
