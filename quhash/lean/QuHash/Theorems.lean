import QuHash.SpaceBridge
import QuHash.Updater
import QuHash.Probability
import QuHash.Rebuild

/-! The two named results in `main.tex`. The final theorem uses the same
collision extractor for set binding and for checkpoint soundness with restart. -/

namespace QuHash

open Auth Binding

variable {α D : Type} [DecidableEq α]

private theorem history_invariant {H : Hash α D} {η s S} (h : History H η s S) :
    Consistent H s ∧ valid s.events ∧ live s.events = S ∧
      ∃ ds, Space.Path Bridge.Step [] ds s.events := by
  induction h with
  | empty => exact ⟨consistent_restore _ _, valid_empty, rfl, [], .nil []⟩
  | @snoc edits s S prior e allowed ih =>
    obtain ⟨hs, hv, hm, ds, path⟩ := ih
    have he : legal s.events e := by unfold legal; rw [hm]; exact allowed
    refine ⟨consistent_step _ hs _, ?_, ?_, (!e.plus) :: ds, ?_⟩
    · rw [events_step]; exact update_valid hv he
    · rw [events_step]; funext x; rw [update_live hv he x, hm]; rfl
    · exact .snoc path ⟨e, rfl, hv, he, events_step _ _ _⟩

theorem history_live {H : Hash α D} {η s S} (h : History H η s S) : live s.events = S :=
  (history_invariant h).2.2.1

theorem history_consistent {H : Hash α D} {η s S} (h : History H η s S) : Consistent H s :=
  (history_invariant h).1

/-- **Queue length** (Lemma `lem:space`). The keys counted by `Bridge.size` are
pairwise distinct (`Bridge.keys_nodup`) and are exactly the abstract set S. -/
theorem queue_length {H : Hash α D} {η s S} (h : History H η s S) :
    s.events.length ≤ 2 * Bridge.size s.events := by
  obtain ⟨_, _, _, _, path⟩ := history_invariant h
  exact Bridge.queue_length path

/-- With λ-bit keys the length field still fits immediately after an honest
append, before a deletion starts its cleanup. -/
theorem length_field_fits (bits : Nat) (q : List (Event (BitVec bits)))
    (bound : q.length ≤ 2 * Bridge.size q) : q.length + 1 < 2^(bits+3) :=
  Cost.transientLength_fits bits _ _ (Bridge.size_le_bits bits q) (by omega)

variable [DecidableEq D]

/-- Specification on already parsed fields. Fixed-width representability is
checked at the wire interface. -/
private def importSpec (H : Hash α D) (C : D) (o : Opening D (Event α)) :
    Option ((α → Bool) × State α D) :=
  if checkValid o.events && decide (digest H o = C) then
    some (live o.events, restore H o) else none

/-- Fuse hashing, length counting, sign checking, and index reconstruction
into a single pass. The accumulator starts at the supplied head. -/
private def readEvents (H : Hash α D) (o : Opening D (Event α)) :=
  o.events.foldl (fun ((h, n, idx, ops) : D × Nat × Bridge.ReadIndex α × Nat) e =>
    (H (.link h e), n+1, Bridge.readOne idx e, ops + Cost.importEventDictOps e))
    (o.head, 0, Bridge.emptyIndex, 0)

omit [DecidableEq D] in
private theorem readEvents_eq (H : Hash α D) (o : Opening D (Event α)) :
    readEvents H o = (chain H o.head o.events, o.events.length, Bridge.rebuild o.events,
      Cost.importDictOps o.events) := by
  suffices general : ∀ (q : List (Event α)) (h : D) (n : Nat) (idx : Bridge.ReadIndex α)
      (ops : Nat), q.foldl (fun ((h, n, idx, ops) : D × Nat × Bridge.ReadIndex α × Nat) e =>
        (H (.link h e), n+1, Bridge.readOne idx e, ops + Cost.importEventDictOps e))
        (h, n, idx, ops) =
        (chain H h q, n + q.length, q.foldl Bridge.readOne idx, ops + Cost.importDictOps q) by
    simpa [readEvents, Bridge.rebuild] using general o.events o.head 0 Bridge.emptyIndex 0
  intro q
  induction q with
  | nil => intro h n idx ops; simp [chain, Cost.importDictOps]
  | cons e q ih =>
    intro h n idx ops
    simpa [chain, Cost.importDictOps, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (H (.link h e)) (n+1) (Bridge.readOne idx e) (ops + Cost.importEventDictOps e)

structure ImportCosts where
  linkHashes : Nat
  rootHashes : Nat
  dictionaryOps : Nat

def meteredImport (H : Hash α D) (C : D) (o : Opening D (Event α)) :
    Option ((α → Bool) × State α D) × ImportCosts :=
  let (tail, n, idx, ops) := readEvents H o
  if idx.ok then
    let result := if H (.root o.head n tail) = C then
      some (fun x => idx.last x == some true, ⟨o.head, o.events, tail, n, idx.minus⟩)
      else none
    (result, ⟨n, 1, ops⟩)
  else (none, ⟨n, 0, ops⟩)

def importOpening (H : Hash α D) (C : D) (o : Opening D (Event α)) :
    Option ((α → Bool) × State α D) :=
  (meteredImport H C o).1

theorem meteredImport_cost (H : Hash α D) (C : D) (o : Opening D (Event α)) :
    (meteredImport H C o).2 =
      ⟨o.events.length, if checkValid o.events then 1 else 0, Cost.importDictOps o.events⟩ := by
  have iffOK := (Bridge.rebuild_valid o.events).trans (checkValid_iff o.events).symm
  cases hb : (Bridge.rebuild o.events).ok <;> cases hc : checkValid o.events <;>
    simp_all [meteredImport, readEvents_eq]

private theorem importOpening_eq (H : Hash α D) (C : D) (o : Opening D (Event α)) :
    importOpening H C o = importSpec H C o := by
  have ok : (Bridge.rebuild o.events).ok = checkValid o.events := by
    have iffOK := (Bridge.rebuild_valid o.events).trans (checkValid_iff o.events).symm
    cases hb : (Bridge.rebuild o.events).ok <;> cases hc : checkValid o.events <;>
      simp_all only [Bool.false_eq_true, not_true_eq_false, iff_false, iff_true]
  have members : (fun x => (Bridge.rebuild o.events).last x == some true) = live o.events := by
    funext x
    rw [Bridge.rebuild_last]
    have hx := Bridge.lastSeen_is_live o.events x
    cases hl : Bridge.lastSeen o.events x with
    | none => cases hv : live o.events x <;> simp_all
    | some b => cases b <;> cases hv : live o.events x <;> simp_all
  have counts : (Bridge.rebuild o.events).minus = minusCount o.events :=
    funext (Bridge.rebuild_minus o.events)
  by_cases hv : checkValid o.events = true <;> by_cases hc : digest H o = C <;>
    simp [digest] at hc <;>
    simp [importOpening, meteredImport, readEvents_eq, ok, members, counts, importSpec,
      restore, digest, hv, hc]

theorem importOpening_spec {H : Hash α D} {C o S s} :
    importOpening H C o = some (S, s) ↔
      valid o.events ∧ digest H o = C ∧ S = live o.events ∧ s = restore H o := by
  rw [importOpening_eq]
  unfold importSpec
  by_cases hv : valid o.events <;> by_cases hc : digest H o = C
  · have ok := (checkValid_iff o.events).mpr hv
    simp [ok, hc, hv, Prod.mk.injEq, eq_comm]
  · simp [hc]
  · have ok : checkValid o.events = false := by
      cases h : checkValid o.events
      · rfl
      · exact False.elim (hv ((checkValid_iff o.events).mp h))
    simp [ok, hv]
  · simp [hc]

private theorem accepted_digest {H : Hash α D} {C o S s}
    (accepted : importOpening H C o = some (S, s)) : digest H o = C := by
  exact (importOpening_spec.mp accepted).2.1

/-- Honest import recovers the entire running state, including the materialized
minus counts, which is stronger than equality of future public digests. -/
theorem honest_import {H : Hash α D} {η s S} (h : History H η s S) :
    importOpening H (commit H s) (opening s) = some (S, s) := by
  obtain ⟨hs, hv, hm, _⟩ := history_invariant h
  have digestOK : digest H (opening s) = commit H s := by
    rw [← commit_restore, hs]
  exact importOpening_spec.mpr ⟨hv, digestOK, hm.symm, hs.symm⟩

theorem honest_import_cost {H : Hash α D} {η s S} (h : History H η s S) :
    let run := meteredImport H (commit H s) (opening s)
    run.1 = some (S, s) ∧ run.2.linkHashes = s.events.length ∧ run.2.rootHashes = 1 ∧
      run.2.dictionaryOps ≤ 8 * Bridge.size s.events := by
  have validQ := (history_invariant h).2.1
  have space := queue_length h
  have dict := (Cost.costs_of_queue_length s.events (Bridge.size s.events) 1 space).2.2.2.1
  exact ⟨honest_import h, by simp [meteredImport_cost, opening, (checkValid_iff _).mpr validQ, dict]⟩

omit [DecidableEq D] in
/-- The public update returns its new state and evaluates the root exactly
once after the endpoint updates. -/
def publicUpdate (H : Hash α D) (s : State α D) (e : Event α) : State α D × D :=
  let next := directStep H s e
  (next, commit H next)

omit [DecidableEq D] in
/-- The completed public update, with the root evaluation charged in addition
to the link hashes, and with the minus-index operations counted separately. -/
def meteredPublicUpdate (H : Hash α D) (s : State α D) (e : Event α) :
    (State α D × D) × Nat × Nat :=
  let (next, cost) := meteredStep H s e
  ((next, commit H next), cost.linkHashes + 1, cost.dictionaryOps)

omit [DecidableEq D] in
theorem meteredPublicUpdate_cost {H : Hash α D} {s : State α D} (hs : Consistent H s)
    (e : Event α) :
    let run := meteredPublicUpdate H s e
    run.1 = publicUpdate H s e ∧ run.2.1 ≤ 14 ∧ run.2.2 ≤ 26 := by
  have ⟨hashes, _, dict⟩ := Cost.worstCaseUpdate s.events e
  unfold meteredPublicUpdate publicUpdate
  rw [directStep_eq H hs, meteredStep_eq H hs]
  exact ⟨rfl, Nat.add_le_add_right hashes 1, dict⟩

omit [DecidableEq D] in
theorem publicUpdate_correct {H : Hash α D} {η s S} (hist : History H η s S)
    {e : Event α} (allowed : S e.key = !e.plus) :
    let result := publicUpdate H s e
    History H (η ++ [e]) result.1 (editSet S e) ∧ result.2 = digest H (opening result.1) := by
  dsimp only [publicUpdate]
  rw [directStep_eq H (history_invariant hist).1]
  have next := hist.snoc e allowed
  exact ⟨next, by rw [← commit_restore, (history_invariant next).1]⟩

/-- All checkpoint and prefix digests in order, or failure at an illegal edit.
With a legal honest continuation, comparing against its successful trace detects
both a failed candidate update and a mismatch at any prefix. -/
def observations (H : Hash α D) (s : State α D) : List (Event α) → Option (List D)
  | [] => some [commit H s]
  | e :: es => if live s.events e.key == !e.plus then
      (observations H (step H s e) es).map (commit H s :: ·) else none

/-- Legality is defined on the abstract set, independently of the queue. -/
def LegalFrom (S : α → Bool) : List (Event α) → Prop
  | [] => True
  | e :: es => S e.key = !e.plus ∧ LegalFrom (editSet S e) es

omit [DecidableEq D] in
theorem legalFrom_append (S : α → Bool) (xs ys : List (Event α)) :
    LegalFrom S (xs ++ ys) ↔ LegalFrom S xs ∧ LegalFrom (xs.foldl editSet S) ys := by
  induction xs generalizing S with
  | nil => simp [LegalFrom]
  | cons e xs ih => simp [LegalFrom, ih, and_assoc]

def checkLegal (S : α → Bool) : List (Event α) → Bool
  | [] => true
  | e :: es => (S e.key == !e.plus) && checkLegal (editSet S e) es

omit [DecidableEq D] in
theorem checkLegal_iff (S : α → Bool) (es : List (Event α)) :
    checkLegal S es = true ↔ LegalFrom S es := by
  induction es generalizing S with
  | nil => simp [checkLegal, LegalFrom]
  | cons e es ih => simp [checkLegal, LegalFrom, ih]

omit [DecidableEq D] in
/-- A legal continuation succeeds at every step and returns one digest for
each prefix, including the empty prefix. -/
theorem honest_continuation {H : Hash α D} {η s S} (hist : History H η s S)
    (δ : List (Event α)) (legalEdits : LegalFrom S δ) :
    ∃ trace, observations H s δ = some trace ∧ trace.length = δ.length + 1 := by
  induction δ generalizing η s S with
  | nil => exact ⟨[commit H s], rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨here, later⟩ := legalEdits
    obtain ⟨tr, run, len⟩ := ih (hist.snoc e here) later
    have hm := (history_invariant hist).2.2.1
    exact ⟨commit H s :: tr, by simp [observations, hm, here, run], by simp [len]⟩

omit [DecidableEq D] in
/-- The observation at index `k` is the digest obtained by running the actual
updater on the first `k` edits. -/
theorem observation_at {H : Hash α D} {s δ trace}
    (hs : Consistent H s) (observed : observations H s δ = some trace)
    (k : Nat) (hk : k ≤ δ.length) :
    trace[k]? = some (commit H ((δ.take k).foldl (directStep H) s)) := by
  induction δ generalizing s k trace with
  | nil =>
    have zero : k = 0 := by simpa using hk
    subst k
    cases Option.some.inj observed
    rfl
  | cons e es ih =>
    unfold observations at observed
    split at observed
    · cases rest : observations H (step H s e) es with
      | none => simp [rest] at observed
      | some tail =>
        have eq : commit H s :: tail = trace := by simpa [rest] using observed
        subst trace
        cases k with
        | zero => rfl
        | succ k =>
          have hk' : k ≤ es.length := by simpa using hk
          change tail[k]? = some (commit H ((es.take k).foldl (directStep H) (directStep H s e)))
          rw [directStep_eq H hs]
          exact ih (consistent_step H hs e) rest k hk'
    · contradiction

theorem honest_restart {H : Hash α D} {η s S S' s'} (hist : History H η s S)
    (imported : importOpening H (commit H s) (opening s) = some (S', s'))
    (δ : List (Event α)) : S' = S ∧ observations H s' δ = observations H s δ := by
  rw [honest_import hist] at imported
  cases Option.some.inj imported
  exact ⟨rfl, rfl⟩

/-- The exact set, the accepted state, and all prefix commitments for the
same legal continuation are recovered by the verifier. -/
theorem honest_restart_prefixes {H : Hash α D} {η s S S' s'}
    (hist : History H η s S)
    (imported : importOpening H (commit H s) (opening s) = some (S', s'))
    (δ : List (Event α)) (legalEdits : LegalFrom S δ) :
    S' = S ∧ ∃ trace, observations H s' δ = some trace ∧ trace.length = δ.length + 1 ∧
      ∀ k ≤ δ.length, trace[k]? = some (commit H ((δ.take k).foldl (directStep H) s)) := by
  obtain ⟨sets, restart⟩ := honest_restart hist imported δ
  obtain ⟨trace, observed, length⟩ := honest_continuation hist δ legalEdits
  exact ⟨sets, trace, restart.trans observed, length,
    observation_at (history_invariant hist).1 observed⟩

def BindingWin (H : Hash α D) (C : D) (a b : Opening D (Event α)) : Prop :=
  ∃ Sa sb Sa' sb', importOpening H C a = some (Sa, sb) ∧
    importOpening H C b = some (Sa', sb') ∧ Sa ≠ Sa'

/-- Honest history, legal continuation, accepted candidate, and the two ways
of winning. The successful honest observation list includes the initial digest. -/
def CheckpointWin (H : Hash α D) (η : List (Event α)) (s : State α D) (S : α → Bool)
    (other : Opening D (Event α)) (δ : List (Event α)) : Prop :=
  History H η s S ∧ ∃ expected S' s',
    observations H s δ = some expected ∧ importOpening H (commit H s) other = some (S', s') ∧
      (S' ≠ S ∨ observations H s' δ ≠ some expected)

def ExtractsCollision (H : Hash α D) (a b : Opening D (Event α)) : Prop :=
  ∃ p, extract H a b = some p ∧ Collision H p

/-- Even when their decoded sets agree, distinct accepted openings give a
collision. A successful restart can therefore authenticate the entire queue. -/
theorem accepted_openings_collision {H : Hash α D} {C a b A B s t}
    (ha : importOpening H C a = some (A, s)) (hb : importOpening H C b = some (B, t))
    (distinct : a ≠ b) : ExtractsCollision H a b :=
  extract_of_distinct H a b distinct ((accepted_digest ha).trans (accepted_digest hb).symm)

theorem binding_reduction {H : Hash α D} {C a b} (win : BindingWin H C a b) :
    ExtractsCollision H a b := by
  obtain ⟨A, s, B, t, ha, hb, ne⟩ := win
  apply accepted_openings_collision ha hb
  intro eq
  subst b
  rw [ha] at hb
  exact ne (congrArg Prod.fst (Option.some.inj hb))

theorem checkpoint_reduction {H : Hash α D} {η s S o δ} (win : CheckpointWin H η s S o δ) :
    ExtractsCollision H (opening s) o := by
  obtain ⟨hist, expected, S', t, obs, accept, bad⟩ := win
  have honest := honest_import hist
  apply accepted_openings_collision honest accept
  intro eq
  rw [← eq, honest] at accept
  have pair := Option.some.inj accept
  have sets := congrArg Prod.fst pair
  have states := congrArg Prod.snd pair
  change S = S' at sets
  change s = t at states
  subst S'; subst t
  exact bad.elim (fun h => h rfl) (fun h => h obs)

/-- **QuHash** (Theorem `thm:main`). Instantiate the digest type with `BitVec λ`
for a one-word λ-bit output. `W` is a uniform word bound on one record of the
linear-space FIFO/dictionary representation. Security conclusions produce the
actual extractor output on each winning run. The corollaries in
`QuHash/Security.lean` lift this to finite samples of setup and adversary coins. -/
theorem quHash {H : Hash α D} {η s S} (hist : History H η s S) (W : Nat) :
    let n := Bridge.size s.events
    (∀ x, x ∈ Bridge.keys s.events ↔ S x = true) ∧
    s.events.length ≤ 2*n ∧
    importOpening H (commit H s) (opening s) = some (S,s) ∧
    (∀ e, let run := meteredStep H s e
          run.1 = step H s e ∧ run.2.linkHashes ≤ 13 ∧
          run.2.cachedLinkHashes ≤ 7 ∧ run.2.dictionaryOps ≤ 26) ∧
    (Cost.openingWords s.events.length ≤ 1 + 4*n ∧
      Cost.openingCopies s.events.length ≤ 1 + 2*n ∧
      s.events.length + 1 ≤ 1 + 2*n ∧ Cost.importDictOps s.events ≤ 8*n ∧
      Cost.retainedWordBudget W s.events n ≤ W*(3 + 5*n)) ∧
    (∀ C a b, BindingWin H C a b → ExtractsCollision H a b) ∧
    (∀ o δ, CheckpointWin H η s S o δ → ExtractsCollision H (opening s) o) := by
  have space := queue_length hist
  have hm := (history_invariant hist).2.2.1
  exact ⟨fun x => (Bridge.mem_keys_iff s.events x).trans (by rw [hm]),
    space, honest_import hist, fun e => by
      rw [meteredStep_eq H (history_invariant hist).1]
      exact ⟨rfl, Cost.worstCaseUpdate _ e⟩, Cost.costs_of_queue_length _ _ W space,
    fun _ _ _ => binding_reduction, fun _ _ => checkpoint_reduction⟩

end QuHash
