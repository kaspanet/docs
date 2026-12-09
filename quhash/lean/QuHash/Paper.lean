import QuHash.BindingSecurity

/-! The paper's main theorem at the public wire interface. -/

namespace QuHash.Paper

open Auth Probability Security

abbrev State (bits : Nat) := Auth.State (Wire.Key bits) (Wire.Key bits)
abbrev Edit (bits : Nat) := Event (Wire.Key bits)

private theorem replay_direct (H : Hash α D) [DecidableEq α]
    (edits : List (Event α)) (s : Auth.State α D) (consistent : Consistent H s) :
    edits.foldl (directStep H) s = edits.foldl (step H) s := by
  induction edits generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [directStep_eq H consistent]
    exact ih _ (consistent_step H consistent e)

/-- The actual state obtained by applying the public updater's state
transition to each edit. -/
def stateAfter (H : Wire.Bits → Wire.Key bits) (edits : List (Edit bits)) : State bits :=
  let hash := Wire.typedHash bits H
  edits.foldl (directStep hash) (init hash)

def membersAfter (edits : List (Edit bits)) : Wire.Key bits → Bool :=
  edits.foldl editSet (fun _ => false)

/-- Deterministic correctness and resource bounds for one legal history.
All lengths and operation counts refer to the implemented wire operations. -/
structure HistoryGuarantees (H : Wire.Bits → Wire.Key bits)
    (edits : List (Edit bits)) (W : Nat) : Prop where
  commitmentWidth :
    (Wire.word (commit (Wire.typedHash bits H) (stateAfter H edits))).length = bits
  decodedSet : ∀ x,
    x ∈ Bridge.keys (stateAfter H edits).events ↔ membersAfter edits x = true
  distinctKeys : (Bridge.keys (stateAfter H edits).events).Nodup
  openingEvents :
    (stateAfter H edits).events.length ≤ 2 * Bridge.size (stateAfter H edits).events
  openingFormat :
    (Wire.serialize (opening (stateAfter H edits))).length =
      bits + (stateAfter H edits).events.length * (bits + 1)
  openingCopies :
    Cost.openingCopies (stateAfter H edits).events.length ≤
      1 + 2 * Bridge.size (stateAfter H edits).events
  retainedWords :
    let q := (stateAfter H edits).events
    Cost.retainedWordBudget W q (Bridge.size q) ≤ W * (3 + 5 * Bridge.size q)
  indexWidth :
    let s := stateAfter H edits
    s.length + 1 < 2 ^ (bits + 3) ∧ ∀ x, s.counts x < 2 ^ (bits + 3)
  wireVerification :
    let s := stateAfter H edits
    let run := Wire.meteredVerify bits H (commit (Wire.typedHash bits H) s)
      (Wire.serialize (opening s))
    run.1 = some (membersAfter edits, s) ∧
      run.2.wordReads = s.events.length + 1 ∧
      run.2.linkHashes = s.events.length ∧ run.2.rootHashes = 1 ∧
      run.2.dictionaryOps ≤ 8 * Bridge.size s.events
  update : ∀ e : Edit bits, membersAfter edits e.key = !e.plus →
    let hash := Wire.typedHash bits H
    let s := stateAfter H edits
    let result := publicUpdate hash s e
    let run := meteredPublicUpdate hash s e
    result.1 = stateAfter H (edits ++ [e]) ∧ result.2 = commit hash result.1 ∧
      run.1 = result ∧ run.2.1 ≤ 14 ∧ run.2.2 ≤ 26
  continuation : ∀ resumedSet resumed,
    let hash := Wire.typedHash bits H
    let s := stateAfter H edits
    Wire.verify bits H (commit hash s) (Wire.serialize (opening s)) = some (resumedSet, resumed) →
    ∀ delta : List (Edit bits), LegalFrom (membersAfter edits) delta →
      resumedSet = membersAfter edits ∧
        ∃ trace, observations hash resumed delta = some trace ∧ trace.length = delta.length + 1 ∧
          ∀ i ≤ delta.length, trace[i]? = some (commit hash (stateAfter H (edits ++ delta.take i)))

/-- The deterministic portion of Theorem `thm:main`, for every legal
history from the empty set and for every selected hash key. -/
theorem history_guarantees (H : Wire.Bits → Wire.Key bits) (edits : List (Edit bits))
    (legal : LegalFrom (fun _ => false) edits) (W : Nat) :
    HistoryGuarantees H edits W := by
  let hash := Wire.typedHash bits H
  let s := stateAfter H edits
  have hist : History hash edits s (membersAfter edits) := by
    have initial : Consistent hash (init hash) := consistent_restore _ _
    simpa only [s, stateAfter, membersAfter, ← replay_direct hash edits (init hash) initial]
      using history_of_legal hash legal
  have space := queue_length hist
  have consistent := history_consistent hist
  have costs := Cost.costs_of_queue_length s.events (Bridge.size s.events) W space
  refine ⟨Wire.word_length _, ?_, Bridge.keys_nodup _, space, Wire.serialize_length _, costs.2.1,
    costs.2.2.2.2, ?_, Wire.meteredVerify_honest hist, ?_, ?_⟩
  · intro x
    exact (Bridge.mem_keys_iff s.events x).trans (by rw [history_live hist])
  · change s.length + 1 < 2 ^ (bits + 3) ∧ ∀ x, s.counts x < 2 ^ (bits + 3)
    have len := congrArg Auth.State.length consistent
    have count := congrArg Auth.State.counts consistent
    change s.events.length = s.length at len
    change minusCount s.events = s.counts at count
    have width := length_field_fits bits s.events space
    refine ⟨len ▸ width, ?_⟩
    intro x
    rw [← count]
    have countBound := Cost.count_le_length s.events x
    omega
  · intro e _
    have sameState : (publicUpdate hash s e).1 = stateAfter H (edits ++ [e]) := by
      simp [publicUpdate, stateAfter, hash, s, List.foldl_append]
    have cost := meteredPublicUpdate_cost consistent e
    exact ⟨sameState, rfl, cost⟩
  · intro resumedSet resumed
    dsimp only
    intro accepted delta legalDelta
    obtain ⟨sets, trace, out, length, agree⟩ :=
      Wire.verify_honest_prefixes hist accepted delta legalDelta
    refine ⟨sets, trace, out, length, ?_⟩
    intro i bound
    simpa [stateAfter, s, hash, List.foldl_append] using agree i bound

/-- Every polynomially bounded denominator is eventually below some
power of the security parameter. This connects the security modules'
inverse-power definition with the paper's positive-polynomial one. -/
theorem negligible_iff_positive_polynomial {T : Nat → Type}
    (law : (n : Nat) → OutcomeLaw (T n)) (event : (n : Nat) → T n → Bool) :
    LawNegligible law event ↔
      ∀ p : Nat → Nat, (∀ n, 0 < p n) → PolynomialTime p →
        ∃ cutoff : Nat, ∀ n ≥ cutoff, (law n).belowInverse (p n) (event n) := by
  constructor
  · intro negligible p _ poly
    obtain ⟨c, d, bound⟩ := poly
    obtain ⟨cutoff, secure⟩ := negligible (d+1)
    refine ⟨max cutoff (max 1 (c * 2^d)), fun n enough => ?_⟩
    have ready : cutoff ≤ n := Nat.le_trans (Nat.le_max_left _ _) enough
    have size : max 1 (c * 2^d) ≤ n := Nat.le_trans (Nat.le_max_right _ _) enough
    have atLeastOne : 1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) size
    have factor : c * 2^d ≤ n := Nat.le_trans (Nat.le_max_right _ _) size
    have larger : p n ≤ n^(d+1) := calc
      _ ≤ c * (n+1)^d := bound n
      _ ≤ c * (2*n)^d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) _)
      _ = (c*2^d)*n^d := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ n^(d+1) := by
        rw [Nat.pow_succ, Nat.mul_comm (n^d) n]
        exact Nat.mul_le_mul_right _ factor
    exact (law n).monoDenominator larger (secure n ready)
  · intro negligible d
    obtain ⟨cutoff, secure⟩ := negligible (fun n => (n+1)^d)
      (fun n => Nat.pow_pos (Nat.succ_pos n)) ⟨1, d, by simp⟩
    exact ⟨cutoff, fun n ready =>
      (law n).monoDenominator (Nat.pow_le_pow_left (Nat.le_succ _) _) (secure n ready)⟩

/-- Theorem `thm:main`. The probabilistic binding conclusion uses the same
wire verifier as the deterministic correctness and resource conclusions. -/
theorem quHash_main (model : QuantumBindingModel)
    (hashP : PolynomialTime model.hashTime) (crh : PostQuantumCollisionResistant model) :
    ComputationallyBinding model ∧
      ∀ {bits} (H : Wire.Bits → Wire.Key bits) (edits : List (Edit bits)),
        LegalFrom (fun _ => false) edits → ∀ W, HistoryGuarantees H edits W :=
  ⟨quHash_computationally_binding model hashP crh, history_guarantees⟩

end QuHash.Paper
