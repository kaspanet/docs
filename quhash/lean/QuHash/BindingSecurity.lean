import QuHash.Security

namespace QuHash.Security

open Probability

/-- A uniform worst-case bound dominated by a polynomial in the security
parameter. The shift by one includes security parameter zero. -/
def PolynomialTime (time : Nat → Nat) : Prop :=
  ∃ coefficient degree : Nat, ∀ bits, time bits ≤ coefficient * (bits + 1) ^ degree

namespace PolynomialTime

theorem mono {f g : Nat → Nat} (bound : ∀ n, f n ≤ g n) (poly : PolynomialTime g) :
    PolynomialTime f := by
  obtain ⟨c, d, h⟩ := poly
  exact ⟨c, d, fun n => Nat.le_trans (bound n) (h n)⟩

theorem constant (c : Nat) : PolynomialTime (fun _ => c) :=
  ⟨c, 0, by simp⟩

theorem parameter : PolynomialTime id :=
  ⟨1, 1, by simp⟩

theorem add {f g : Nat → Nat} (hf : PolynomialTime f) (hg : PolynomialTime g) :
    PolynomialTime (fun n => f n + g n) := by
  obtain ⟨c, d, boundF⟩ := hf
  obtain ⟨e, r, boundG⟩ := hg
  refine ⟨c+e, max d r, fun n => ?_⟩
  have f' := Nat.le_trans (boundF n)
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left d r)))
  have g' := Nat.le_trans (boundG n)
    (Nat.mul_le_mul_left e (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right d r)))
  rw [Nat.add_mul]
  exact Nat.add_le_add f' g'

theorem mul {f g : Nat → Nat} (hf : PolynomialTime f) (hg : PolynomialTime g) :
    PolynomialTime (fun n => f n * g n) := by
  obtain ⟨c, d, boundF⟩ := hf
  obtain ⟨e, r, boundG⟩ := hg
  refine ⟨c*e, d+r, fun n => ?_⟩
  calc
    _ ≤ (c * (n+1)^d) * (e * (n+1)^r) := Nat.mul_le_mul (boundF n) (boundG n)
    _ = _ := by rw [Nat.pow_add]; ac_rfl

end PolynomialTime

/-- The classical bit-cost model charges each parser or extractor
operation at the common local allowance `(width + 1)^2`. Here `width`
bounds the word widths as well as the bits needed for counters and
indices. An allowance of `width` additional operations covers the
frame and trace traversals and output encoding. Each hash call also
costs the public evaluator's time. -/
def bindingReductionTime (bits length hashTime : Nat) (work : Wire.ReductionCosts) : Nat :=
  let width := bits + length + 4
  (width + work.wordReads + work.linkHashes + work.comparisons) * (width+1) ^ 2 +
    work.linkHashes * hashTime

/-- Worst-case cost for the classical suffix when the number of bits
written by the first stage is at most `cap`. -/
def bindingPostprocessingTime (bits cap hashTime : Nat) : Nat :=
  bindingReductionTime bits cap hashTime ⟨cap+2, cap, cap+1⟩

/-- The metered finder respects the composed program's worst-case bound
on all outputs of the binding adversary. -/
theorem bindingPostprocessingTime_bound (t : WireBindingTrial bits)
    (cap hashTime : Nat) (output : t.left.length + t.right.length ≤ cap) :
    bindingReductionTime bits (t.left.length + t.right.length) hashTime
        (Wire.meteredReduce bits t.H t.left t.right).2 ≤
      bindingPostprocessingTime bits cap hashTime := by
  obtain ⟨reads, hashes, comparisons⟩ := Wire.meteredReduce_bound bits t.H t.left t.right
  dsimp only [bindingPostprocessingTime, bindingReductionTime]
  refine Nat.add_le_add (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
    (Nat.mul_le_mul_right _ (by omega))

theorem polynomial_binding_postprocessing {cap hashTime : Nat → Nat}
    (output : PolynomialTime cap) (eval : PolynomialTime hashTime) :
    PolynomialTime (fun n => bindingPostprocessingTime n (cap n) (hashTime n)) := by
  let width n := n + cap n + 4
  have w : PolynomialTime width :=
    (PolynomialTime.parameter.add output).add (PolynomialTime.constant 4)
  have reads := output.add (PolynomialTime.constant 2)
  have comparisons := output.add (PolynomialTime.constant 1)
  have word := w.add (PolynomialTime.constant 1)
  simpa only [bindingPostprocessingTime, bindingReductionTime, width, Nat.pow_two] using
    ((((w.add reads).add output).add comparisons).mul (word.mul word)).add (output.mul eval)

open Auth

/-- Meter the honest checkpoint reconstruction. The reduction can replay
any explicitly supplied history. Winning the checkpoint game separately
requires a legal history. -/
private def replayMetered (H : Hash α D) [DecidableEq α] (s : State α D) :
    List (Event α) → State α D × Nat × Nat
  | [] => (s, 0, 0)
  | e :: es =>
    let next := meteredStep H s e
    let rest := replayMetered H next.1 es
    (rest.1, next.2.linkHashes + rest.2.1, next.2.dictionaryOps + rest.2.2)

private theorem replayMetered_spec (H : Hash α D) [DecidableEq α] {s : State α D}
    (consistent : Consistent H s) (es : List (Event α)) :
    let replay := replayMetered H s es
    replay.1 = es.foldl (step H) s ∧ replay.2.1 ≤ 13*es.length ∧
      replay.2.2 ≤ 26*es.length := by
  induction es generalizing s with
  | nil => simp [replayMetered]
  | cons e es ih =>
    obtain ⟨same, hashes, ops⟩ := ih (consistent_step H consistent e)
    have ⟨hashBound, _, opBound⟩ := Cost.worstCaseUpdate s.events e
    simp only [replayMetered, meteredStep_eq H consistent, List.foldl_cons, List.length_cons]
    exact ⟨same, by omega, by omega⟩

private theorem scan_does_not_grow [DecidableEq α] (q : List (Event α)) :
    (scan q).length ≤ q.length := by
  cases q with
  | nil => simp [scan]
  | cons e es =>
    by_cases rotate : e.plus && (minusCount es e.key == 0)
    · simp [scan, rotate]
    · simp [scan, rotate]

private theorem sweep_does_not_grow [DecidableEq α] (k : Nat) (q : List (Event α)) :
    (sweep k q).length ≤ q.length := by
  induction k generalizing q with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (ih (scan q)) (scan_does_not_grow q)

private theorem step_length_bound (H : Hash α D) [DecidableEq α] (s : State α D)
    (e : Event α) : (step H s e).events.length ≤ s.events.length + 1 := by
  rw [events_step, update, updateWithBudget]
  split
  · simp
  · simpa using sweep_does_not_grow _ (s.events ++ [e])

private theorem replay_length_bound (H : Hash α D) [DecidableEq α] (s : State α D)
    (es : List (Event α)) : (es.foldl (step H) s).events.length ≤ s.events.length + es.length := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    have rest := ih (step H s e)
    have first := step_length_bound H s e
    simp only [List.foldl_cons, List.length_cons]
    omega

private theorem honest_frame_bound (t : WireCheckpointTrial bits) :
    t.honest.length ≤ bits + t.history.length * (bits + 1) := by
  unfold WireCheckpointTrial.honest
  rw [Wire.serialize_length]
  have bound := replay_length_bound (Wire.typedHash bits t.H)
    (init (Wire.typedHash bits t.H)) t.history
  have events : t.state.events.length ≤ t.history.length := by
    simpa [WireCheckpointTrial.state, init, restore] using bound
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (bits + 1) events) bits

/-- Both the public init hash and the authenticated replay operations
are included before comparing the reconstructed opening with the candidate. -/
def meteredCheckpoint (t : WireCheckpointTrial bits) :
    Option (Wire.Bits × Wire.Bits) × Nat × Nat × Wire.ReductionCosts :=
  let H := Wire.typedHash bits t.H
  let replay := replayMetered H (init H) t.history
  let reduction := Wire.meteredReduce bits t.H (Wire.serialize (opening replay.1)) t.candidate
  (reduction.1, replay.2.1+1, replay.2.2, reduction.2)

theorem meteredCheckpoint_spec (t : WireCheckpointTrial bits) :
    let run := meteredCheckpoint t
    run.1 = Wire.reduce bits t.H t.honest t.candidate ∧
      run.2.1 ≤ 1 + 13*t.history.length ∧ run.2.2.1 ≤ 26*t.history.length ∧
      run.2.2.2 = (Wire.meteredReduce bits t.H t.honest t.candidate).2 := by
  let H := Wire.typedHash bits t.H
  have consistent : Consistent H (init H) := consistent_restore _ _
  obtain ⟨state, hashes, ops⟩ := replayMetered_spec H consistent t.history
  change (replayMetered H (init H) t.history).1 = t.state at state
  change (replayMetered (Wire.typedHash bits t.H) (init (Wire.typedHash bits t.H))
    t.history).1 = t.state at state
  dsimp only [meteredCheckpoint]
  rw [state, Wire.meteredReduce_eq]
  exact ⟨rfl, by simpa [H, Nat.add_comm] using (Nat.add_le_add_left hashes 1), ops, rfl⟩

/-- Classical replay and opening generation. A per-edit allowance
covers bounded FIFO operations and the index work under a polynomial
representation. It may use a sequential list representation. -/
def checkpointReplayTime (bits edits hashTime : Nat) : Nat :=
  let width := bits + edits + 4
  (1+13*edits)*hashTime + (width + 40*edits)*(width+1)^2

def checkpointPostprocessingTime (bits cap hashTime : Nat) : Nat :=
  checkpointReplayTime bits cap hashTime + bindingPostprocessingTime bits (bits+cap) hashTime

theorem polynomial_checkpoint_postprocessing {cap hashTime : Nat → Nat}
    (output : PolynomialTime cap) (eval : PolynomialTime hashTime) :
    PolynomialTime (fun n => checkpointPostprocessingTime n (cap n) (hashTime n)) := by
  let width n := n + cap n + 4
  have w := (PolynomialTime.parameter.add output).add (PolynomialTime.constant 4)
  have out := PolynomialTime.parameter.add output
  have word := w.add (PolynomialTime.constant 1)
  have replay := ((PolynomialTime.constant 1).add
    ((PolynomialTime.constant 13).mul output)).mul eval
  have localCost := (w.add ((PolynomialTime.constant 40).mul output)).mul (word.mul word)
  simpa only [checkpointPostprocessingTime, checkpointReplayTime, width, Nat.pow_two] using
    (replay.add localCost).add (polynomial_binding_postprocessing out eval)

/-- The checkpoint meter is bounded for every outcome, including illegal
histories and malformed candidates. Each supplied event occupies (bits+1)
bits. The reconstructed opening has at most one event per supplied edit. -/
theorem checkpointPostprocessingTime_bound (t : WireCheckpointTrial bits)
    (cap hashTime : Nat) (output : t.history.length * (bits+1) + t.candidate.length ≤ cap) :
    let run := meteredCheckpoint t
    let width := bits + t.history.length + 4
    run.2.1 * hashTime + (width + t.history.length + run.2.1 + run.2.2.1 - 1)*(width+1)^2 +
      bindingReductionTime bits (t.honest.length + t.candidate.length) hashTime run.2.2.2 ≤
      checkpointPostprocessingTime bits cap hashTime := by
  obtain ⟨_, hashes, ops, exactExtract⟩ := meteredCheckpoint_spec t
  have frameBound := honest_frame_bound t
  have historyBound : t.history.length ≤ cap := by
    rw [Nat.mul_add, Nat.mul_one] at output
    omega
  let frames : WireBindingTrial bits := ⟨t.H, 0, t.honest, t.candidate⟩
  have extraction := bindingPostprocessingTime_bound frames (bits+cap) hashTime
    (show t.honest.length + t.candidate.length ≤ bits+cap by omega)
  dsimp only [checkpointPostprocessingTime, checkpointReplayTime]
  rw [exactExtract]
  refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))) extraction

/-- An exact probability-law interface with strict tests against arbitrary
rational thresholds. This lets the model compare the whole key marginal,
while the security reductions need only inverse-powers and monotonicity. -/
structure GameLaw (T : Type u) where
  below : Nat → Nat → (T → Bool) → Prop
  mono : ∀ {a b e f}, (∀ t, e t = true → f t = true) → below a b f → below a b e
  monoDenominator : ∀ {num small large event}, small ≤ large →
    below num large event → below num small event

def GameLaw.map (law : GameLaw T) (f : T → U) : GameLaw U where
  below a b event := law.below a b (event ∘ f)
  mono implication := law.mono (fun t => implication (f t))
  monoDenominator := law.monoDenominator

def GameLaw.inverse (law : GameLaw T) : OutcomeLaw T where
  belowInverse d := law.below 1 d
  mono := law.mono
  monoDenominator := law.monoDenominator

/-- A single family supplies the public key law, the evaluator under that
key, and the collision game's domain. The latter contains the fixed
wire formats and may include other inputs as well. -/
structure PublicHashFamily where
  Key : Nat → Type
  setup : (n : Nat) → GameLaw (Key n)
  eval : (n : Nat) → Key n → Wire.Bits → Wire.Key n
  evaluatorTime : Nat → Nat
  domain : Nat → Wire.Bits → Bool
  acceptsWire : ∀ n x, Wire.admissible n x = true → domain n x = true

/-- The backend supplies a uniform quantum program's worst-case time
and its exact joint law of public key and measured classical output.
The output explicitly occupies at most its runtime in bits. Every
program has the common setup law as its key marginal. -/
structure QuantumStage (family : PublicHashFamily) (Output : Nat → Type)
    (writtenBits : (n : Nat) → Output n → Nat) where
  time : Nat → Nat
  jointLaw : (n : Nat) → GameLaw (family.Key n × {out : Output n // writtenBits n out ≤ time n})
  keyLaw : ∀ n a b event, (jointLaw n).below a b (event ∘ Prod.fst) ↔
    (family.setup n).below a b event

structure BindingOutput (n : Nat) where
  commitment : Wire.Key n
  left : Wire.Bits
  right : Wire.Bits

def BindingOutput.writtenBits (n : Nat) (o : BindingOutput n) : Nat :=
  n + o.left.length + o.right.length

structure CheckpointOutput (n : Nat) where
  history : List (Event (Wire.Key n))
  candidate : Wire.Bits

def CheckpointOutput.writtenBits (n : Nat) (o : CheckpointOutput n) : Nat :=
  o.history.length * (n+1) + o.candidate.length

abbrev CollisionOutput (_n : Nat) := Option (Wire.Bits × Wire.Bits)

def collisionWrittenBits (_n : Nat) : CollisionOutput _n → Nat
  | none => 0
  | some (x, y) => x.length + y.length

/-- Interface to a uniform QPT backend. These stages model executions on the
sampled public key. The classical suffixes below are separate fixed programs. -/
structure QuantumBindingModel where
  family : PublicHashFamily
  BindingMachine : Type
  CheckpointMachine : Type
  CollisionMachine : Type
  bindingStage : BindingMachine → QuantumStage family BindingOutput BindingOutput.writtenBits
  checkpointStage : CheckpointMachine → QuantumStage family CheckpointOutput CheckpointOutput.writtenBits
  collisionStage : CollisionMachine → QuantumStage family CollisionOutput collisionWrittenBits

def QuantumBindingModel.hashTime (model : QuantumBindingModel) : Nat → Nat :=
  model.family.evaluatorTime

def QuantumBindingModel.bindingTime (model : QuantumBindingModel) (A : model.BindingMachine) :
    Nat → Nat := (model.bindingStage A).time

def QuantumBindingModel.checkpointTime (model : QuantumBindingModel) (A : model.CheckpointMachine) :
    Nat → Nat := (model.checkpointStage A).time

def QuantumBindingModel.bindingTrial (model : QuantumBindingModel) (A : model.BindingMachine)
    {n : Nat}
    (out : model.family.Key n × {o : BindingOutput n //
      BindingOutput.writtenBits n o ≤ model.bindingTime A n}) : WireBindingTrial n :=
  ⟨model.family.eval n out.1, out.2.val.commitment, out.2.val.left, out.2.val.right⟩

def QuantumBindingModel.checkpointTrial (model : QuantumBindingModel) (A : model.CheckpointMachine)
    {n : Nat}
    (out : model.family.Key n × {o : CheckpointOutput n //
      CheckpointOutput.writtenBits n o ≤ model.checkpointTime A n}) : WireCheckpointTrial n :=
  ⟨model.family.eval n out.1, out.2.val.history, out.2.val.candidate⟩

/-- A uniform collision program can run natively or append one of the
fixed deterministic reducers to a quantum stage at its output interface. -/
inductive CollisionAlgorithm (model : QuantumBindingModel) where
  | native (B : model.CollisionMachine)
  | fromBinding (A : model.BindingMachine)
  | fromCheckpoint (A : model.CheckpointMachine)

def CollisionAlgorithm.time {model : QuantumBindingModel} :
    CollisionAlgorithm model → Nat → Nat
  | .native B => (model.collisionStage B).time
  | .fromBinding A => fun n =>
    model.bindingTime A n + bindingPostprocessingTime n (model.bindingTime A n) (model.hashTime n)
  | .fromCheckpoint A => fun n =>
    model.checkpointTime A n +
      checkpointPostprocessingTime n (model.checkpointTime A n) (model.hashTime n)

/-- Compose on the measured classical output and retain the original key
in the collision experiment. The key is never sampled again. -/
def CollisionAlgorithm.law {model : QuantumBindingModel} :
    CollisionAlgorithm model → (n : Nat) → GameLaw (model.family.Key n × CollisionOutput n)
  | .native B => fun n => ((model.collisionStage B).jointLaw n).map fun t => ⟨t.1, t.2.val⟩
  | .fromBinding A => fun n => ((model.bindingStage A).jointLaw n).map fun t =>
    let binding := model.bindingTrial A t
    ⟨t.1, (Wire.meteredReduce n binding.H binding.left binding.right).1⟩
  | .fromCheckpoint A => fun n => ((model.checkpointStage A).jointLaw n).map fun t =>
    ⟨t.1, (meteredCheckpoint (model.checkpointTrial A t)).1⟩

theorem CollisionAlgorithm.same_setup {model : QuantumBindingModel} (B : CollisionAlgorithm model)
    (n a b : Nat) (event : model.family.Key n → Bool) :
    (B.law n).below a b (event ∘ Prod.fst) ↔ (model.family.setup n).below a b event := by
  cases B with
  | native B => exact (model.collisionStage B).keyLaw n a b event
  | fromBinding A => exact (model.bindingStage A).keyLaw n a b event
  | fromCheckpoint A => exact (model.checkpointStage A).keyLaw n a b event

def PublicHashFamily.collisionWins (family : PublicHashFamily) (n : Nat) :
    family.Key n × CollisionOutput n → Bool
  | (_, none) => false
  | (k, some (x, y)) =>
    family.domain n x && family.domain n y && (x != y) && (family.eval n k x == family.eval n k y)

theorem PublicHashFamily.wire_collision_wins (family : PublicHashFamily) {n : Nat}
    {k : family.Key n} {candidate : CollisionOutput n}
    (win : wireCollision n (family.eval n k) candidate = true) :
    family.collisionWins n (k, candidate) = true := by
  cases candidate with
  | none => simp [wireCollision] at win
  | some p =>
    obtain ⟨x,y⟩ := p
    simp only [wireCollision, Bool.and_eq_true] at win
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨family.acceptsWire _ _ win.1.1.1,
        family.acceptsWire _ _ win.1.1.2⟩, win.1.2⟩, win.2⟩

/-- With the prefix run only once, every binding run fits the compiled
program's advertised worst-case budget. -/
theorem binding_collision_time {model : QuantumBindingModel} (A : model.BindingMachine)
    {n : Nat} (t : WireBindingTrial n)
    (output : t.left.length + t.right.length ≤ model.bindingTime A n) :
    model.bindingTime A n +
      bindingReductionTime n (t.left.length + t.right.length) (model.hashTime n)
        (Wire.meteredReduce n t.H t.left t.right).2 ≤
      (CollisionAlgorithm.fromBinding A).time n :=
  Nat.add_le_add_left (bindingPostprocessingTime_bound t _ _ output) _

theorem binding_collision_qpt {model : QuantumBindingModel} (A : model.BindingMachine)
    (qpt : PolynomialTime (model.bindingTime A)) (hashP : PolynomialTime model.hashTime) :
    PolynomialTime (CollisionAlgorithm.fromBinding A).time :=
  qpt.add (polynomial_binding_postprocessing qpt hashP)

/-- A checkpoint run fits the advertised budget, including reconstruction
and the initialization hash. The stage's output cap includes every
explicitly written edit as well as the serialized candidate. -/
theorem checkpoint_collision_time {model : QuantumBindingModel} (A : model.CheckpointMachine)
    {n : Nat} (t : WireCheckpointTrial n)
    (output : t.history.length * (n+1) + t.candidate.length ≤ model.checkpointTime A n) :
    let run := meteredCheckpoint t
    let width := n + t.history.length + 4
    model.checkpointTime A n +
      (run.2.1 * model.hashTime n +
        (width + t.history.length + run.2.1 + run.2.2.1 - 1)*(width+1)^2 +
        bindingReductionTime n (t.honest.length + t.candidate.length) (model.hashTime n)
          run.2.2.2) ≤
      (CollisionAlgorithm.fromCheckpoint A).time n :=
  Nat.add_le_add_left (checkpointPostprocessingTime_bound t _ _ output) _

theorem checkpoint_collision_qpt {model : QuantumBindingModel} (A : model.CheckpointMachine)
    (qpt : PolynomialTime (model.checkpointTime A)) (hashP : PolynomialTime model.hashTime) :
    PolynomialTime (CollisionAlgorithm.fromCheckpoint A).time :=
  qpt.add (polynomial_checkpoint_postprocessing qpt hashP)

def PostQuantumCollisionResistant (model : QuantumBindingModel) : Prop :=
  ∀ B : CollisionAlgorithm model, PolynomialTime B.time →
    LawNegligible (fun n => (B.law n).inverse) model.family.collisionWins

/-- A backend that encodes the composed programs in its native machine
syntax can transfer native collision resistance through exact execution
and a polynomial implementation overhead. -/
structure CollisionCompiler (model : QuantumBindingModel) where
  compile : CollisionAlgorithm model → model.CollisionMachine
  time : ∀ B, PolynomialTime B.time → PolynomialTime (model.collisionStage (compile B)).time
  law : ∀ B n a b event, (B.law n).below a b event ↔
    ((CollisionAlgorithm.native (compile B)).law n).below a b event

def NativeCollisionResistant (model : QuantumBindingModel) : Prop :=
  ∀ B : model.CollisionMachine, PolynomialTime (model.collisionStage B).time →
    LawNegligible (fun n => ((CollisionAlgorithm.native B).law n).inverse)
      model.family.collisionWins

theorem postQuantumCollisionResistant_of_native {model : QuantumBindingModel}
    (compiler : CollisionCompiler model) (crh : NativeCollisionResistant model) :
    PostQuantumCollisionResistant model := by
  intro B qpt degree
  obtain ⟨cutoff, negligible⟩ := crh (compiler.compile B) (compiler.time B qpt) degree
  exact ⟨cutoff, fun n hn => (compiler.law B n 1 (n^degree) _).mpr (negligible n hn)⟩

def ComputationallyBinding (model : QuantumBindingModel) : Prop :=
  ∀ A : model.BindingMachine, PolynomialTime (model.bindingTime A) →
    LawNegligible (fun n => ((model.bindingStage A).jointLaw n).inverse)
      (fun _ t => (model.bindingTrial A t).winsGame)

def ComputationallyCheckpointSound (model : QuantumBindingModel) : Prop :=
  ∀ A : model.CheckpointMachine, PolynomialTime (model.checkpointTime A) →
    LawNegligible (fun n => ((model.checkpointStage A).jointLaw n).inverse)
      (fun _ t => (model.checkpointTrial A t).winsGame)

/-- An efficiently evaluable post-quantum CRH makes QuHash computationally
binding. The collision adversary's law uses the actual wire extractor. -/
theorem quHash_computationally_binding (model : QuantumBindingModel)
    (hashP : PolynomialTime model.hashTime) (crh : PostQuantumCollisionResistant model) :
    ComputationallyBinding model := by
  intro A qpt
  let B : CollisionAlgorithm model := .fromBinding A
  have secure := crh B (binding_collision_qpt A qpt hashP)
  intro degree
  obtain ⟨cutoff, bound⟩ := secure degree
  refine ⟨cutoff, fun n hn => ((model.bindingStage A).jointLaw n).mono ?_ (bound n hn)⟩
  intro out win
  have collision := WireBindingTrial.reduce (model.bindingTrial A out) win
  apply PublicHashFamily.wire_collision_wins
  simpa [B, CollisionAlgorithm.law, GameLaw.map, Function.comp_def,
    WireBindingTrial.collision, Wire.meteredReduce_eq] using collision

/-- With a polynomial-time source of the explicitly written history and
candidate, an alternate accepted opening at an honest checkpoint has
negligible probability under the same CRH assumption. -/
theorem quHash_checkpoint_sound (model : QuantumBindingModel)
    (hashP : PolynomialTime model.hashTime) (crh : PostQuantumCollisionResistant model) :
    ComputationallyCheckpointSound model := by
  intro A qpt
  let B : CollisionAlgorithm model := .fromCheckpoint A
  have secure := crh B (checkpoint_collision_qpt A qpt hashP)
  intro degree
  obtain ⟨cutoff, bound⟩ := secure degree
  refine ⟨cutoff, fun n hn => ((model.checkpointStage A).jointLaw n).mono ?_ (bound n hn)⟩
  intro out win
  let t := model.checkpointTrial A out
  have collision := WireCheckpointTrial.reduce t win
  apply PublicHashFamily.wire_collision_wins
  have same := (meteredCheckpoint_spec t).1
  exact same.symm ▸ collision

/-- A differing observation along any legal shared continuation implies
a checkpoint win. An unequal observation also covers the case where the
candidate fails at an edit and the honest continuation succeeds. -/
theorem WireCheckpointTrial.covers_divergent_continuation (t : WireCheckpointTrial bits)
    {S s} (legalHistory : LegalFrom (fun _ => false) t.history)
    (accepted : t.imported = some (S, s))
    (δ : List (Event (Wire.Key bits)))
    (diverges : observations (Wire.typedHash bits t.H) s δ ≠
      observations (Wire.typedHash bits t.H) t.state δ) : t.winsGame = true :=
  t.covers_restart legalHistory accepted (Or.inr (fun same => by simp [same] at diverges))

end QuHash.Security
