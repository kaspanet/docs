import QuHash.Wire
import QuHash.Probability

namespace QuHash.Security

open Auth Binding Probability

/-- A public hash key is represented by the function selected by setup.
A sample may repeat keys/replies according to their actual probability. -/
structure BindingTrial (bits : Nat) where
  H : Hash (BitVec bits) (BitVec bits)
  commitment : BitVec bits
  left : Opening (BitVec bits) (Event (BitVec bits))
  right : Opening (BitVec bits) (Event (BitVec bits))

structure CheckpointTrial (bits : Nat) where
  H : Hash (BitVec bits) (BitVec bits)
  history : List (Event (BitVec bits))
  candidate : Opening (BitVec bits) (Event (BitVec bits))
  continuation : List (Event (BitVec bits))

variable {α D : Type} [DecidableEq α]

/-- The collision game tests the actual output of the extractor. -/
def collisionBit [DecidableEq D] (H : Hash α D) (a b : Opening D (Event α)) : Bool :=
  match extract H a b with
  | none => false
  | some p => decide (p.1 ≠ p.2 ∧ H p.1 = H p.2)

private theorem collisionBit_of_extracts [DecidableEq D] {H : Hash α D} {a b}
    (h : ExtractsCollision H a b) : collisionBit H a b = true := by
  obtain ⟨p, hp, hc⟩ := h
  simp [collisionBit, hp, hc.1, hc.2]

/-- A witness to differing decoded sets must occur in one of the two queues.
This decides set inequality without enumerating the full key universe. -/
private def different (a b : List (Event α)) (A B : α → Bool) : Bool :=
  (a.map Event.key ++ b.map Event.key).any (fun x => A x != B x)

private theorem different_iff {a b : List (Event α)} {A B : α → Bool}
    (ha : A = live a) (hb : B = live b) : different a b A B = true ↔ A ≠ B := by
  subst A B
  simp only [different, List.any_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨x, _, differentAt⟩ same
    exact differentAt (congrFun same x)
  · intro ne
    apply Classical.byContradiction
    intro none
    apply ne
    funext x
    by_cases present : x ∈ a.map Event.key ++ b.map Event.key
    · exact Classical.byContradiction (fun diff => none ⟨x, present, diff⟩)
    · have absentA : x ∉ a.map Event.key := fun hm => present (List.mem_append_left _ hm)
      have absentB : x ∉ b.map Event.key := fun hm => present (List.mem_append_right _ hm)
      rw [live_of_absent absentA, live_of_absent absentB]

def BindingTrial.collision (t : BindingTrial bits) := collisionBit t.H t.left t.right

def BindingTrial.winsGame (t : BindingTrial bits) : Bool :=
  match importOpening t.H t.commitment t.left, importOpening t.H t.commitment t.right with
  | some (A, _), some (B, _) => different t.left.events t.right.events A B
  | _, _ => false

theorem BindingTrial.wins_iff (t : BindingTrial bits) :
    t.winsGame = true ↔ BindingWin t.H t.commitment t.left t.right := by
  cases ha : importOpening t.H t.commitment t.left with
  | none => simp [BindingTrial.winsGame, BindingWin, ha]
  | some left =>
    obtain ⟨A, s⟩ := left
    cases hb : importOpening t.H t.commitment t.right with
    | none => simp [BindingTrial.winsGame, BindingWin, ha, hb]
    | some right =>
      obtain ⟨B, u⟩ := right
      have setA := (importOpening_spec.mp ha).2.2.1
      have setB := (importOpening_spec.mp hb).2.2.1
      simp [BindingTrial.winsGame, BindingWin, ha, hb, different_iff setA setB, Prod.mk.injEq]

def CheckpointTrial.state (t : CheckpointTrial bits) := t.history.foldl (step t.H) (init t.H)

def CheckpointTrial.members (t : CheckpointTrial bits) := t.history.foldl editSet (fun _ => false)

def CheckpointTrial.collision (t : CheckpointTrial bits) :=
  collisionBit t.H (opening t.state) t.candidate

def CheckpointTrial.winsGame (t : CheckpointTrial bits) : Bool :=
  checkLegal (fun _ => false) t.history &&
    match observations t.H t.state t.continuation, importOpening t.H (commit t.H t.state) t.candidate with
    | some expected, some (S', s') =>
      different t.candidate.events t.state.events S' t.members ||
        (observations t.H s' t.continuation != some expected)
    | _, _ => false

/-- The reduction simulates the honest history on the same public key. -/
theorem replay_history {H : Hash α D} {η s S} (h : History H η s S) :
    η.foldl (step H) (init H) = s ∧ η.foldl editSet (fun _ => false) = S := by
  induction h with
  | empty => exact ⟨rfl, rfl⟩
  | snoc _ _ _ ih => simp [List.foldl_append, ih.1, ih.2]

theorem history_legal {H : Hash α D} {η s S} (h : History H η s S) :
    LegalFrom (fun _ => false) η := by
  induction h with
  | empty => trivial
  | snoc prior e allowed ih =>
    exact (legalFrom_append _ _ _).mpr ⟨ih, by
      rw [(replay_history prior).2]
      exact ⟨allowed, trivial⟩⟩

theorem history_of_legal (H : Hash α D) {η : List (Event α)}
    (h : LegalFrom (fun _ => false) η) :
    History H η (η.foldl (step H) (init H)) (η.foldl editSet (fun _ => false)) := by
  suffices replay : ∀ rev : List (Event α), LegalFrom (fun _ => false) rev.reverse →
      History H rev.reverse (rev.reverse.foldl (step H) (init H))
        (rev.reverse.foldl editSet (fun _ => false)) by
    simpa using replay η.reverse (by simpa using h)
  intro rev
  induction rev with
  | nil => exact fun _ => .empty
  | cons e rev ih =>
    simp only [List.reverse_cons, legalFrom_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rintro ⟨legalPrefix, allowed, _⟩
    exact (ih legalPrefix).snoc e allowed

theorem CheckpointTrial.wins_iff (t : CheckpointTrial bits) :
    t.winsGame = true ↔ CheckpointWin t.H t.history t.state t.members t.candidate t.continuation := by
  have validHistory : checkLegal (fun _ => false) t.history = true ↔
      History t.H t.history t.state t.members :=
    (checkLegal_iff _ _).trans ⟨history_of_legal t.H, history_legal⟩
  by_cases legalHistory : checkLegal (fun _ => false) t.history = true
  · have hist := validHistory.mp legalHistory
    cases ho : observations t.H t.state t.continuation with
    | none => simp [CheckpointTrial.winsGame, CheckpointWin, legalHistory, ho]
    | some expected =>
      cases ha : importOpening t.H (commit t.H t.state) t.candidate with
      | none => simp [CheckpointTrial.winsGame, CheckpointWin, legalHistory, ho, ha]
      | some candidate =>
        obtain ⟨S', s'⟩ := candidate
        have setA := (importOpening_spec.mp ha).2.2.1
        have setB := (history_live hist).symm
        simp [CheckpointTrial.winsGame, CheckpointWin, legalHistory, hist, ho, ha,
          different_iff setA setB, Prod.mk.injEq]
        exact ⟨fun bad => ⟨S', s', ⟨rfl, rfl⟩, bad⟩, by
          rintro ⟨_, _, ⟨rfl, rfl⟩, bad⟩
          exact bad⟩
  · have illegal : ¬History t.H t.history t.state t.members := fun h => legalHistory (validHistory.mpr h)
    simp [CheckpointTrial.winsGame, CheckpointWin, legalHistory, illegal]

theorem BindingTrial.reduce (t : BindingTrial bits) (h : t.winsGame = true) :
    t.collision = true :=
  collisionBit_of_extracts (binding_reduction (t.wins_iff.mp h))

theorem CheckpointTrial.reduce (t : CheckpointTrial bits) (h : t.winsGame = true) :
    t.collision = true :=
  collisionBit_of_extracts (checkpoint_reduction (t.wins_iff.mp h))

/-- The concrete advantage inequalities. Both sides have the same denominator,
namely the number of equally likely joint setup and adversary random tapes. -/
theorem binding_advantage (sample : List (BindingTrial bits)) :
    wins BindingTrial.winsGame sample ≤ wins BindingTrial.collision sample :=
  wins_mono BindingTrial.reduce sample

theorem checkpoint_advantage (sample : List (CheckpointTrial bits)) :
    wins CheckpointTrial.winsGame sample ≤ wins CheckpointTrial.collision sample :=
  wins_mono CheckpointTrial.reduce sample

/-- Finite-sample probability corollaries of the executable reductions. -/
theorem binding_negligible (samples : (bits : Nat) → List (BindingTrial bits))
    (cr : Negligible samples (fun _ => BindingTrial.collision)) :
    Negligible samples (fun _ => BindingTrial.winsGame) :=
  negligible_of_reduction (fun _ => BindingTrial.reduce) cr

theorem checkpoint_negligible (samples : (bits : Nat) → List (CheckpointTrial bits))
    (cr : Negligible samples (fun _ => CheckpointTrial.collision)) :
    Negligible samples (fun _ => CheckpointTrial.winsGame) :=
  negligible_of_reduction (fun _ => CheckpointTrial.reduce) cr

/-- One joint outcome of public setup and the adversary's classical output
in the paper's binding game. -/
structure WireBindingTrial (bits : Nat) where
  H : Wire.Bits → Wire.Key bits
  commitment : Wire.Key bits
  left : Wire.Bits
  right : Wire.Bits

def WireBindingTrial.winsGame (t : WireBindingTrial bits) : Bool :=
  match Wire.verify bits t.H t.commitment t.left, Wire.verify bits t.H t.commitment t.right with
  | some (A, s), some (B, u) => different s.events u.events A B
  | _, _ => false

theorem WireBindingTrial.wins_iff (t : WireBindingTrial bits) : t.winsGame = true ↔
    ∃ A B s u, Wire.verify bits t.H t.commitment t.left = some (A, s) ∧
      Wire.verify bits t.H t.commitment t.right = some (B, u) ∧ A ≠ B := by
  cases ha : Wire.verify bits t.H t.commitment t.left with
  | none => simp [WireBindingTrial.winsGame, ha]
  | some left =>
    obtain ⟨A, s⟩ := left
    cases hb : Wire.verify bits t.H t.commitment t.right with
    | none => simp [WireBindingTrial.winsGame, ha, hb]
    | some right =>
      obtain ⟨B, u⟩ := right
      obtain ⟨_, _, _, _, _, setA, stA⟩ := Wire.verify_spec.mp ha
      obtain ⟨_, _, _, _, _, setB, stB⟩ := Wire.verify_spec.mp hb
      have eqA : A = live s.events := by rw [stA]; exact setA
      have eqB : B = live u.events := by rw [stB]; exact setB
      simp [WireBindingTrial.winsGame, ha, hb, different_iff eqA eqB, Prod.mk.injEq]

/-- The collision challenger tests the exact encoded inputs returned by the
deterministic postprocessing of the adversary's classical output. -/
def wireCollision (bits : Nat) (H : Wire.Bits → Wire.Key bits) : Option (Wire.Bits × Wire.Bits) → Bool
  | none => false
  | some (x, y) => Wire.admissible bits x && Wire.admissible bits y && (x != y) && (H x == H y)

theorem wireCollision_success {H : Wire.Bits → Wire.Key bits} {left right x y}
    (out : Wire.reduce bits H left right = some (x, y)) (ne : x ≠ y) (eq : H x = H y) :
    wireCollision bits H (Wire.reduce bits H left right) = true := by
  obtain ⟨hx, hy⟩ := Wire.reduce_admissible out
  simp [wireCollision, out, hx, hy, ne, eq]

def WireBindingTrial.collision (t : WireBindingTrial bits) : Bool :=
  wireCollision bits t.H (Wire.reduce bits t.H t.left t.right)

theorem WireBindingTrial.reduce (t : WireBindingTrial bits) (win : t.winsGame = true) :
    t.collision = true := by
  obtain ⟨A, B, s, u, ha, hb, distinct⟩ := t.wins_iff.mp win
  obtain ⟨x, y, out, differentInputs, equalHash⟩ := Wire.binding_reduce ha hb distinct
  exact wireCollision_success out differentInputs equalHash

/-- Advantage transfer for any exact joint law over setup and adversary
outputs, including a law supplied by a quantum adversary model. -/
theorem wire_binding_negligible (law : (bits : Nat) → OutcomeLaw (WireBindingTrial bits))
    (cr : LawNegligible law (fun _ => WireBindingTrial.collision)) :
    LawNegligible law (fun _ => WireBindingTrial.winsGame) :=
  law_negligible_of_reduction (fun _ => WireBindingTrial.reduce) cr

/-- At a checkpoint it suffices to test acceptance of a different serialized
opening. This covers every alternate decoded set and every divergent restart. -/
structure WireCheckpointTrial (bits : Nat) where
  H : Wire.Bits → Wire.Key bits
  history : List (Event (Wire.Key bits))
  candidate : Wire.Bits

def WireCheckpointTrial.state (t : WireCheckpointTrial bits) :=
  t.history.foldl (step (Wire.typedHash bits t.H)) (init (Wire.typedHash bits t.H))

def WireCheckpointTrial.honest (t : WireCheckpointTrial bits) : Wire.Bits :=
  Wire.serialize (opening t.state)

def WireCheckpointTrial.imported (t : WireCheckpointTrial bits) :=
  Wire.verify bits t.H (commit (Wire.typedHash bits t.H) t.state) t.candidate

def WireCheckpointTrial.winsGame (t : WireCheckpointTrial bits) : Bool :=
  checkLegal (fun _ => false) t.history && t.imported.isSome && (t.honest != t.candidate)

def WireCheckpointTrial.collision (t : WireCheckpointTrial bits) : Bool :=
  wireCollision bits t.H (Wire.reduce bits t.H t.honest t.candidate)

theorem WireCheckpointTrial.covers_restart (t : WireCheckpointTrial bits)
    {S s} (legalHistory : LegalFrom (fun _ => false) t.history)
    (accepted : t.imported = some (S, s))
    (different : S ≠ t.history.foldl editSet (fun _ => false) ∨ s ≠ t.state) :
    t.winsGame = true := by
  have hist := history_of_legal (Wire.typedHash bits t.H) legalHistory
  have distinct : t.honest ≠ t.candidate := by
    intro same
    unfold WireCheckpointTrial.imported at accepted
    rw [← same] at accepted
    have result := Option.some.inj ((Wire.honest_verify hist).symm.trans accepted)
    exact different.elim (fun ne => ne (congrArg Prod.fst result).symm)
      (fun ne => ne (congrArg Prod.snd result).symm)
  simp [WireCheckpointTrial.winsGame, (checkLegal_iff _ _).mpr legalHistory, accepted, distinct]

theorem WireCheckpointTrial.reduce (t : WireCheckpointTrial bits) (win : t.winsGame = true) :
    t.collision = true := by
  simp only [WireCheckpointTrial.winsGame, Bool.and_eq_true, bne_iff_ne] at win
  have hist := history_of_legal (Wire.typedHash bits t.H) ((checkLegal_iff _ _).mp win.1.1)
  have honest := Wire.honest_verify hist
  cases imp : t.imported with
  | none => simp [imp] at win
  | some candidate =>
    obtain ⟨A, s⟩ := candidate
    obtain ⟨x, y, out, distinct, equalHash⟩ := Wire.distinct_accepted_reduce honest imp win.2
    exact wireCollision_success out distinct equalHash

theorem wire_checkpoint_negligible (law : (bits : Nat) → OutcomeLaw (WireCheckpointTrial bits))
    (cr : LawNegligible law (fun _ => WireCheckpointTrial.collision)) :
    LawNegligible law (fun _ => WireCheckpointTrial.winsGame) :=
  law_negligible_of_reduction (fun _ => WireCheckpointTrial.reduce) cr

end QuHash.Security
