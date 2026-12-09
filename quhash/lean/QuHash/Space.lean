import Init

/-! The counting argument for the Queue length lemma. The state and edit
relation are parameters so that the FIFO accounting can be proved separately.
The suffix in the paper corresponds to the newest entries of the edit list. -/

namespace QuHash.Space

variable {σ : Type}

/-- Edits are listed most recent first. The bit is true for a deletion. -/
inductive Path (Step : σ → Bool → σ → Prop) : σ → List Bool → σ → Prop where
  | nil (s : σ) : Path Step s [] s
  | snoc {a es b d c} (prior : Path Step a es b) (edit : Step b d c) :
      Path Step a (d :: es) c

variable {Step : σ → Bool → σ → Prop}

/-- Isolate the deletion followed by exactly `d` more deletions. -/
private theorem cut {a es b} (p : Path Step a es b) (d : Nat)
    (enough : d < es.count true) :
    ∃ m m' early late, Path Step a early m ∧ Step m true m' ∧ Path Step m' late b ∧
      late.count true = d ∧ early.length < es.length := by
  induction p generalizing d with
  | nil => simp at enough
  | @snoc es b flag c prior edit ih =>
    cases flag with
    | false =>
      obtain ⟨m, m', early, late, before, first, after_, hc, ht⟩ :=
        ih d (by simpa using enough)
      exact ⟨m, m', early, false :: late, before, first, .snoc after_ edit,
        by simp [hc], by simp only [List.length_cons]; omega⟩
    | true =>
      cases d with
      | zero => exact ⟨b, c, es, [], prior, edit, .nil c, rfl, by simp⟩
      | succ d =>
        obtain ⟨m, m', early, late, before, first, after_, hc, ht⟩ :=
          ih d (by simpa [List.count_cons] using enough)
        exact ⟨m, m', early, true :: late, before, first, .snoc after_ edit,
          by simp [hc], by simp only [List.length_cons]; omega⟩

/-- Reading an interval backwards, the live size can grow by at most
one per deletion. -/
private theorem live_before (live : σ → Nat)
    (loss : ∀ {a d b}, Step a d b → live a ≤ live b + (if d then 1 else 0))
    {a es b} (p : Path Step a es b) : live a ≤ live b + es.count true := by
  induction p with
  | nil => simp
  | @snoc es b d c _ edit ih =>
    have h := loss edit
    cases d <;> simp at h ⊢ <;> omega

/-- A bound scaled by `den`, with candidate ratio `(den + gap) / den`.
The closure inequality is the paper's quadratic after clearing denominators. -/
theorem queue_length_of_budget {empty : σ} (length live active : σ → Nat)
    (budget den gap : Nat)
    (closure : (den + gap) * (2 * den + gap) ≤ gap * (den * budget))
    (loss : ∀ {a d b}, Step a d b → live a ≤ live b + (if d then 1 else 0))
    (history : ∀ {es b}, Path Step empty es b → active b ≤ es.count true)
    (observation : ∀ {es b}, Path Step empty es b → length b ≤ live b + 2 * active b)
    (survival : ∀ {a m es b}, Step a true m → Path Step m es b →
        es.count true < active b → budget * (es.count true + 1) ≤ length a)
    {es b} (p : Path Step empty es b) : den * length b ≤ (den + gap) * live b := by
  suffices all : ∀ k (edits : List Bool) (s : σ), edits.length = k →
      Path Step empty edits s → den * length s ≤ (den + gap) * live s from
    all es.length es b rfl p
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro edits s hk run
    have count := observation run
    have scaledCount := Nat.mul_le_mul_left den count
    rw [Nat.mul_add] at scaledCount
    change den * length s ≤ den * live s + den * (2 * active s) at scaledCount
    rw [Nat.add_mul]
    cases ha : active s with
    | zero => simpa [ha] using Nat.le_trans scaledCount (by simp [ha])
    | succ d =>
      have enough := history run
      obtain ⟨m, m', early, late, before, first, after_, hc, ht⟩ :=
        cut run d (by omega)
      have old := ih early.length (by omega) early m rfl before
      have inspected := survival first after_ (by omega)
      have firstLoss : live m ≤ live m' + 1 := by simpa using loss first
      have restLoss := live_before live loss after_
      have liveLoss : live m ≤ live s + (d + 1) := by omega
      let coefficient := den + gap
      have budgetBound : (den * budget) * (d + 1) ≤
          coefficient * live s + coefficient * (d + 1) := by
        have scans := Nat.mul_le_mul_left den inspected
        have earlier := Nat.mul_le_mul_left coefficient liveLoss
        rw [hc, ← Nat.mul_assoc] at scans
        rw [Nat.mul_add] at earlier
        exact Nat.le_trans scans (Nat.le_trans old earlier)
      have compared : (gap * (den * budget)) * (d + 1) ≤
          (gap * coefficient) * live s + (gap * coefficient) * (d + 1) := by
        simpa only [Nat.mul_add, ← Nat.mul_assoc] using
          Nat.mul_le_mul_left gap budgetBound
      have close : coefficient * (2 * den) + gap * coefficient ≤ gap * (den * budget) := by
        change coefficient * (2 * den + gap) ≤ _ at closure
        simpa only [Nat.mul_add, Nat.mul_comm coefficient gap] using closure
      have scaledClose := Nat.mul_le_mul_right (d + 1) close
      rw [Nat.add_mul] at scaledClose
      have twice : (2 * den) * (d + 1) ≤ gap * live s := by
        by_cases positive : 0 < coefficient
        · apply Nat.le_of_mul_le_mul_left _ positive
          rw [Nat.mul_left_comm coefficient gap, ← Nat.mul_assoc gap coefficient,
            ← Nat.mul_assoc coefficient (2 * den)]
          omega
        · have zero : den = 0 ∧ gap = 0 := by dsimp [coefficient] at positive; omega
          simp [zero.1, zero.2]
      rw [ha, ← Nat.mul_assoc, Nat.mul_comm den 2] at scaledCount
      omega

/-- Budgeted cleanup with rounding loss, in the paper's scaled arithmetic.
`inspectionsNum / inspectionsDen` is the per-deletion lower bound before
rounding. The candidate space bound is `((den + gap) * live + slack) / den`. -/
theorem queue_length_of_rounded_budget {empty : σ} (length live active : σ → Nat)
    (inspectionsNum inspectionsDen den gap slack rounding : Nat)
    (ratePositive : inspectionsDen * (den + gap) < den * inspectionsNum)
    (ratio : 2 * den * (inspectionsDen * (den + gap)) ≤
      gap * (den * inspectionsNum - inspectionsDen * (den + gap)))
    (roundingAbsorbed : 2 * den * (inspectionsDen * slack + den * rounding) ≤
      slack * (den * inspectionsNum - inspectionsDen * (den + gap)))
    (loss : ∀ {a d b}, Step a d b → live a ≤ live b + (if d then 1 else 0))
    (history : ∀ {es b}, Path Step empty es b → active b ≤ es.count true)
    (observation : ∀ {es b}, Path Step empty es b → length b ≤ live b + 2 * active b)
    (survival : ∀ {a m es b}, Step a true m → Path Step m es b →
        es.count true < active b →
        inspectionsNum * (es.count true + 1) ≤ inspectionsDen * length a + rounding)
    {es b} (p : Path Step empty es b) : den * length b ≤ (den + gap) * live b + slack := by
  let c := den + gap
  let growth := den * inspectionsNum - inspectionsDen * c
  have growthPositive : 0 < growth := Nat.sub_pos_of_lt ratePositive
  have sum : growth + inspectionsDen * c = den * inspectionsNum :=
    Nat.sub_add_cancel (Nat.le_of_lt ratePositive)
  suffices all : ∀ k (edits : List Bool) (s : σ), edits.length = k →
      Path Step empty edits s → den * length s ≤ c * live s + slack from
    all es.length es b rfl p
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro edits s hk run
    have count := Nat.mul_le_mul_left den (observation run)
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm den 2] at count
    change den * length s ≤ den * live s + (2 * den) * active s at count
    change den * length s ≤ (den + gap) * live s + slack
    rw [Nat.add_mul]
    cases ha : active s with
    | zero => simp [ha] at count; omega
    | succ d =>
      have enough := history run
      obtain ⟨m, m', early, late, before, first, after_, hc, ht⟩ :=
        cut run d (by omega)
      have old := ih early.length (by omega) early m rfl before
      have inspected := survival first after_ (by omega)
      rw [hc] at inspected
      have firstLoss : live m ≤ live m' + 1 := by simpa using loss first
      have restLoss := live_before live loss after_
      have liveLoss : live m ≤ live s + (d + 1) := by omega
      have scaledInspections := Nat.mul_le_mul_left den inspected
      rw [Nat.mul_add den (inspectionsDen * length m), ← Nat.mul_assoc den inspectionsNum,
        Nat.mul_left_comm den inspectionsDen] at scaledInspections
      have scaledOld := Nat.mul_le_mul_left inspectionsDen old
      rw [Nat.mul_add inspectionsDen (c*live m), ← Nat.mul_assoc inspectionsDen c] at scaledOld
      have scaledLoss := Nat.mul_le_mul_left (inspectionsDen*c) liveLoss
      rw [Nat.mul_add (inspectionsDen*c) (live s)] at scaledLoss
      rw [← sum, Nat.add_mul] at scaledInspections
      have survivalBound : growth * (d + 1) ≤
          (inspectionsDen*c)*live s + (inspectionsDen*slack+den*rounding) := by omega
      have result : (2 * den) * (d + 1) ≤ gap * live s + slack := by
        have scaled := Nat.mul_le_mul_left (2*den) survivalBound
        rw [Nat.mul_add (2*den) ((inspectionsDen*c)*live s), ← Nat.mul_assoc (2*den) growth,
          ← Nat.mul_assoc (2*den) (inspectionsDen*c)] at scaled
        change (2*den)*(inspectionsDen*c) ≤ gap*growth at ratio
        change (2*den)*(inspectionsDen*slack+den*rounding) ≤ slack*growth at roundingAbsorbed
        have r := Nat.mul_le_mul_right (live s) ratio
        have bounded : (2*den)*(growth*(d+1)) ≤
            (gap*growth)*live s + slack*growth := by
          rw [← Nat.mul_assoc]
          omega
        have reform : (2*den)*(growth*(d+1)) = growth*((2*den)*(d+1)) := by ac_rfl
        have reformRight : (gap*growth)*live s + slack*growth =
            growth*(gap*live s + slack) := by
          rw [Nat.mul_add]
          ac_rfl
        rw [reform, reformRight] at bounded
        exact Nat.le_of_mul_le_mul_left bounded growthPositive
      rw [ha] at count
      omega

end QuHash.Space
