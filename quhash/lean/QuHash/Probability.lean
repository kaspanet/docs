import Init

namespace QuHash.Probability

/-- Count successful runs on a finite sample of uniform random tapes. Repeating an
outcome in the sample represents its multiplicity. The security games share the
same setup and adversary coins. -/
def wins (event : T → Bool) : List T → Nat
  | [] => 0
  | tape :: tapes => (if event tape then 1 else 0) + wins event tapes

theorem wins_mono {a b : T → Bool} (h : ∀ t, a t = true → b t = true)
    (tapes : List T) : wins a tapes ≤ wins b tapes := by
  induction tapes with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have step : (if a t then 1 else 0 : Nat) ≤ (if b t then 1 else 0) := by
      cases ha : a t with
      | false => simp
      | true => simp [h t ha]
    exact Nat.add_le_add step ih

/-- Inverse-power formulation of negligibility for `wins / sample size`,
with nonzero denominators and the strict bounds from the paper. -/
def Negligible {T : Nat → Type u} (samples : (bits : Nat) → List (T bits))
    (event : (bits : Nat) → T bits → Bool) : Prop :=
  (∀ bits, 0 < (samples bits).length) ∧
    ∀ k : Nat, ∃ cutoff : Nat, ∀ bits ≥ cutoff,
      bits ^ k * wins (event bits) (samples bits) < (samples bits).length

/-- A pointwise reduction on the same random tapes has no loss in success
probability. In particular collision resistance implies negligible game success
for the corresponding efficient extractor. -/
theorem negligible_of_reduction {T : Nat → Type u}
    {samples : (bits : Nat) → List (T bits)}
    {game collision : (bits : Nat) → T bits → Bool}
    (reduce : ∀ bits t, game bits t = true → collision bits t = true)
    (cr : Negligible samples collision) : Negligible samples game := by
  refine ⟨cr.1, fun k => ?_⟩
  obtain ⟨cutoff, hc⟩ := cr.2 k
  refine ⟨cutoff, fun bits afterCutoff => ?_⟩
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (wins_mono (reduce bits) _)) (hc bits afterCutoff)

/-- The part of an exact probability law used by a pointwise reduction.
`belowInverse d event` stands for the event probability being below `1/d`.
This interface also applies when the outcome probabilities are irrational. -/
structure OutcomeLaw (T : Type u) where
  belowInverse : Nat → (T → Bool) → Prop
  mono : ∀ {d a b}, (∀ t, a t = true → b t = true) → belowInverse d b → belowInverse d a
  monoDenominator : ∀ {small large event}, small ≤ large →
    belowInverse large event → belowInverse small event

def LawNegligible {T : Nat → Type u} (law : (bits : Nat) → OutcomeLaw (T bits))
    (event : (bits : Nat) → T bits → Bool) : Prop :=
  ∀ k : Nat, ∃ cutoff : Nat, ∀ bits ≥ cutoff, (law bits).belowInverse (bits ^ k) (event bits)

theorem law_negligible_of_reduction {T : Nat → Type u}
    {law : (bits : Nat) → OutcomeLaw (T bits)} {game collision : (bits : Nat) → T bits → Bool}
    (reduce : ∀ bits t, game bits t = true → collision bits t = true)
    (cr : LawNegligible law collision) : LawNegligible law game := by
  intro k
  obtain ⟨cutoff, h⟩ := cr k
  exact ⟨cutoff, fun bits enough => (law bits).mono (reduce bits) (h bits enough)⟩

def sampleLaw (sample : List T) : OutcomeLaw T where
  belowInverse denominator event := denominator * wins event sample < sample.length
  mono implies success := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (wins_mono implies _)) success
  monoDenominator ordered below :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ordered) below

theorem sampleLaw_negligible {T : Nat → Type u} (samples : (bits : Nat) → List (T bits))
    (event : (bits : Nat) → T bits → Bool) (nonempty : ∀ bits, 0 < (samples bits).length) :
    LawNegligible (fun bits => sampleLaw (samples bits)) event ↔ Negligible samples event :=
  ⟨fun small => ⟨nonempty, small⟩, fun small => small.2⟩

end QuHash.Probability
