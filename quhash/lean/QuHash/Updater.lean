import QuHash.State

namespace QuHash.Auth

variable {α D : Type} [DecidableEq α]

/-- Overwrite the one affected dictionary key. Zero is the absent-key value. -/
private def writeCount (m : α → Nat) (key : α) (value : Nat) (x : α) : Nat :=
  if key = x then value else m x

private def popUsing (s : State α D) (e : Event α) (q : List (Event α)) (head : D) : State α D :=
  let counts := if e.plus then s.counts else
    writeCount s.counts e.key (s.counts e.key - 1)
  ⟨head, q, s.tail, s.length - 1, counts⟩

/-- Execute a single authenticated endpoint operation. A plus leaves the
dictionary alone. A minus reads and writes its own key exactly once. -/
private def applyAction (H : Hash α D) (s : State α D) : Cost.Action α → State α D
  | .append e =>
    let counts := if e.plus then s.counts else
      writeCount s.counts e.key (s.counts e.key + 1)
    ⟨s.head, s.events ++ [e], H (.link s.tail e), s.length + 1, counts⟩
  | .pop _ =>
    match s.events with
    | [] => s
    | e :: q => popUsing s e q (H (.link s.head e))

private theorem applyAction_eq (H : Hash α D) (s : State α D) (a : Cost.Action α) :
    applyAction H s a = perform H s a := by
  cases a with
  | append e =>
    simp only [applyAction, perform]
    congr 1
    funext x
    cases e.plus <;> by_cases hx : e.key = x <;> simp [writeCount, hx]
  | pop event =>
    cases h : s.events with
    | nil => simp [applyAction, perform, h]
    | cons e q =>
      simp only [applyAction, perform, h, popUsing]
      congr 1
      funext x
      cases e.plus <;> by_cases hx : e.key = x <;> simp [writeCount, hx]

/-- The observer can count operations. Choosing Unit eliminates the observer's
state. Every operation updates the authenticated state immediately. -/
private def act (H : Hash α D) (observe : β → Cost.Action α → β)
    (st : State α D × β) (a : Cost.Action α) : State α D × β :=
  (applyAction H st.1 a, observe st.2 a)

private def inspect (view : σ → State α D) (execute : σ → Cost.Action α → σ) (st : σ) : σ :=
  match (view st).events with
  | [] => st
  | e :: _ =>
    let popped := execute st (.pop e)
    if e.plus && ((view st).counts e.key == 0) then execute popped (.append e)
    else popped

private def sweepWith (view : σ → State α D) (execute : σ → Cost.Action α → σ) : Nat → σ → σ
  | 0, st => st
  | k+1, st => sweepWith view execute k (inspect view execute st)

private def editWith (view : σ → State α D) (execute : σ → Cost.Action α → σ)
    (st : σ) (e : Event α) : σ :=
  let added := execute st (.append e)
  if e.plus then added else sweepWith view execute (min 6 (view added).length) added

private abbrev inspectHead (H : Hash α D) (observe : β → Cost.Action α → β) :=
  inspect Prod.fst (act H observe)

private abbrev scanN (H : Hash α D) (observe : β → Cost.Action α → β) :=
  sweepWith Prod.fst (act H observe)

private abbrev runEdit (H : Hash α D) (observe : β → Cost.Action α → β) :=
  editWith Prod.fst (act H observe)

/-- Execute an edit using only the cached endpoints, length, index and FIFO
operations. Fix the scan budget immediately after appending the deletion. -/
def directStep (H : Hash α D) (s : State α D) (e : Event α) : State α D :=
  (runEdit H (fun (_ : Unit) _ => ()) (s, ()) e).1

private theorem index_append (m : α → Nat) (e : Event α) :
    Cost.indexAction m (.append e) = fun x =>
      m x + (if e.key = x ∧ e.plus = false then 1 else 0) := by funext x; rfl

private theorem index_pop (m : α → Nat) (e : Event α) :
    Cost.indexAction m (.pop e) = fun x =>
      m x - (if e.key = x ∧ e.plus = false then 1 else 0) := by funext x; rfl

private theorem inspect_exact (H : Hash α D) (obs : β → Cost.Action α → β)
    (st : State α D × β) :
    let plan := Cost.indexedScanPlan st.1.counts st.1.events
    inspectHead H obs st = plan.foldl (act H obs) st ∧
    (inspectHead H obs st).1.events = Cost.runPlan st.1.events plan ∧
    (inspectHead H obs st).1.counts = plan.foldl Cost.indexAction st.1.counts := by
  dsimp only
  cases h : st.1.events with
  | nil => simp [inspectHead, inspect, h, Cost.indexedScanPlan, Cost.runPlan]
  | cons e q =>
    by_cases keep : (e.plus && (st.1.counts e.key == 0)) = true
    · simp only [inspectHead, inspect, h, Cost.indexedScanPlan, if_pos keep, List.foldl_cons,
        List.foldl_nil, true_and]
      simp [act, applyAction_eq, perform, h, Cost.runPlan, Cost.runAction, index_append, index_pop]
    · simp only [inspectHead, inspect, h, Cost.indexedScanPlan, if_neg keep, List.foldl_cons,
        List.foldl_nil, true_and]
      simp [act, applyAction_eq, perform, h, Cost.runPlan, Cost.runAction, index_pop]

private theorem scanN_exact (H : Hash α D) (obs : β → Cost.Action α → β) (k : Nat)
    (st : State α D × β) : scanN H obs k st =
      (Cost.indexedSweepPlan k st.1.events st.1.counts).foldl (act H obs) st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    obtain ⟨stateEq, eventsEq, countsEq⟩ := inspect_exact H obs st
    simp only [scanN, sweepWith, Cost.indexedSweepPlan, List.foldl_append]
    change scanN H obs k (inspectHead H obs st) = _
    rw [ih, eventsEq, countsEq, stateEq]

private theorem runEdit_exact (H : Hash α D) (obs : β → Cost.Action α → β)
    (st : State α D × β) (e : Event α) : runEdit H obs st e =
      (Cost.indexedUpdatePlan st.1.events st.1.length st.1.counts e).foldl (act H obs) st := by
  cases hp : e.plus with
  | true => simp [runEdit, editWith, Cost.indexedUpdatePlan, hp]
  | false =>
    simp only [runEdit, editWith, Cost.indexedUpdatePlan, hp, Bool.false_eq_true, if_false, List.foldl_cons]
    change scanN H obs _ _ = _
    rw [scanN_exact]
    simp [act, applyAction_eq, perform, index_append]

private theorem observe_fold (H : Hash α D) (obs : β → Cost.Action α → β)
    (plan : List (Cost.Action α)) (st : State α D × β) :
    plan.foldl (act H obs) st = (plan.foldl (perform H) st.1, plan.foldl obs st.2) := by
  induction plan generalizing st with
  | nil => exact (Prod.eta st).symm
  | cons a p ih =>
    simp only [List.foldl_cons, ih, act, applyAction_eq]

private theorem observe_edit (H : Hash α D) {s : State α D} (hs : Consistent H s)
    (e : Event α) (obs : β → Cost.Action α → β) (start : β) :
    runEdit H obs (s, start) e = (step H s e, (Cost.updatePlan s.events e).foldl obs start) := by
  have lengthEq : s.events.length = s.length := congrArg State.length hs
  have countsEq : minusCount s.events = s.counts := congrArg State.counts hs
  rw [runEdit_exact, observe_fold]
  simp only [← lengthEq, ← countsEq, Cost.indexedUpdatePlan_exact, step]

theorem directStep_eq (H : Hash α D) {s : State α D} (hs : Consistent H s)
    (e : Event α) : directStep H s e = step H s e := by
  unfold directStep
  rw [observe_edit H hs]

/-- Charge the hash on each endpoint access, the append hash in the variant
with cached per-entry hashes, and the index work on the inspected key. -/
private def charge (c : Cost.UpdateCosts) : Cost.Action α → Cost.UpdateCosts
  | .append e => ⟨c.linkHashes+1, c.cachedLinkHashes+1, c.dictionaryOps + (if e.plus then 0 else 2)⟩
  | .pop e => ⟨c.linkHashes+1, c.cachedLinkHashes, c.dictionaryOps + (if e.plus then 1 else 2)⟩

omit [DecidableEq α] in
private theorem charge_fold (p : List (Cost.Action α)) (c : Cost.UpdateCosts) :
    p.foldl charge c =
      ⟨c.linkHashes + p.length, c.cachedLinkHashes + Cost.appendCount p,
       c.dictionaryOps + Cost.dictionaryOps p⟩ := by
  induction p generalizing c with
  | nil => simp [Cost.appendCount, Cost.dictionaryOps]
  | cons a p ih =>
    cases a <;> simp [ih, charge, Cost.appendCount, Cost.dictionaryOps] <;> omega

/-- The same streaming edit as directStep, with operation counters enabled. -/
def meteredStep (H : Hash α D) (s : State α D) (e : Event α) :
    State α D × Cost.UpdateCosts :=
  runEdit H charge (s, ⟨0,0,0⟩) e

theorem meteredStep_eq (H : Hash α D) {s : State α D} (hs : Consistent H s)
    (e : Event α) : meteredStep H s e = (step H s e, Cost.updateCosts s.events e) := by
  unfold meteredStep
  rw [observe_edit H hs, charge_fold]
  simp [Cost.updateCosts]

/-- The optional FIFO cache stores the chain output after each entry. -/
structure CachedState (α D : Type) where
  base : State α D
  outputs : List D

private def linkOutputs (H : Hash α D) (head : D) : List (Event α) → List D
  | [] => []
  | e :: q =>
    let h := H (.link head e)
    h :: linkOutputs H h q

omit [DecidableEq α] in
private theorem linkOutputs_snoc (H : Hash α D) (head : D) (q : List (Event α)) (e : Event α) :
    linkOutputs H head (q ++ [e]) =
      linkOutputs H head q ++ [H (.link (Binding.chain H head q) e)] := by
  induction q generalizing head with
  | nil => rfl
  | cons first rest ih => simp [linkOutputs, Binding.chain, ih]

def cacheState (H : Hash α D) (s : State α D) : CachedState α D :=
  ⟨s, linkOutputs H s.head s.events⟩

def CacheConsistent (H : Hash α D) (s : CachedState α D) : Prop :=
  Consistent H s.base ∧ s.outputs = (cacheState H s.base).outputs

theorem cacheState_consistent (H : Hash α D) {s : State α D} (h : Consistent H s) :
    CacheConsistent H (cacheState H s) := ⟨h, rfl⟩

private def cachedAction (H : Hash α D) (s : CachedState α D) : Cost.Action α → CachedState α D
  | .append e =>
    let next := applyAction H s.base (.append e)
    ⟨next, s.outputs ++ [next.tail]⟩
  | .pop _ =>
    match s.base.events, s.outputs with
    | e :: rest, head :: outputs => ⟨popUsing s.base e rest head, outputs⟩
    | _, _ => s

private theorem cachedAction_correct (H : Hash α D) {s : CachedState α D}
    (h : CacheConsistent H s) (a : Cost.Action α) :
    (cachedAction H s a).base = applyAction H s.base a ∧ CacheConsistent H (cachedAction H s a) := by
  obtain ⟨base, outputs⟩ := h
  have next : Consistent H (applyAction H s.base a) := by
    rw [applyAction_eq]
    exact consistent_perform H base a
  change s.outputs = linkOutputs H s.base.head s.base.events at outputs
  cases a with
  | append e =>
    refine ⟨rfl, next, ?_⟩
    have tail : Binding.chain H s.base.head s.base.events = s.base.tail := congrArg State.tail base
    change s.outputs ++ [H (.link s.base.tail e)] = linkOutputs H s.base.head (s.base.events ++ [e])
    rw [outputs, linkOutputs_snoc, tail]
  | pop a =>
    cases q : s.base.events with
    | nil => simp [cachedAction, applyAction, q, CacheConsistent, cacheState, base, outputs]
    | cons e rest =>
      have heads : s.outputs = H (.link s.base.head e) :: linkOutputs H (H (.link s.base.head e)) rest := by
        rw [outputs, q, linkOutputs]
      have projection : (cachedAction H s (.pop a)).base = applyAction H s.base (.pop a) := by
        simp [cachedAction, applyAction, q, heads]
      refine ⟨projection, projection ▸ next, ?_⟩
      simp [cachedAction, cacheState, popUsing, q, heads]

omit [DecidableEq α] in
/-- The plain and cached updaters execute the same schedule. Their execution
views agree, and each corresponding action preserves the simulation. -/
private theorem editWith_refines {σ τ : Type} {view₁ : σ → State α D} {view₂ : τ → State α D}
    {op₁ : σ → Cost.Action α → σ} {op₂ : τ → Cost.Action α → τ} (R : σ → τ → Prop)
    (same : ∀ {s t}, R s t → view₁ s = view₂ t)
    (action : ∀ {s t}, R s t → ∀ a, R (op₁ s a) (op₂ t a))
    {s : σ} {t : τ} (related : R s t) (e : Event α) :
    R (editWith view₁ op₁ s e) (editWith view₂ op₂ t e) := by
  have inspect_related : ∀ {s t}, R s t → R (inspect view₁ op₁ s) (inspect view₂ op₂ t) := by
    intro s t h
    have eq := same h
    cases q : (view₂ t).events with
    | nil => simpa [inspect, eq, q] using h
    | cons first rest =>
      by_cases keep : (first.plus && ((view₂ t).counts first.key == 0)) = true
      · simpa [inspect, eq, q, keep] using action (action h (.pop first)) (.append first)
      · simpa [inspect, eq, q, keep] using action h (.pop first)
  have sweep_related : ∀ (k : Nat) {s t}, R s t →
      R (sweepWith view₁ op₁ k s) (sweepWith view₂ op₂ k t) := by
    intro k
    induction k with
    | zero => exact fun h => h
    | succ k ih => exact fun h => ih (inspect_related h)
  have added := action related (.append e)
  cases plus : e.plus with
  | true => simpa [editWith, plus] using added
  | false =>
    simpa [editWith, plus, same added] using sweep_related (min 6 (view₂ (op₂ t (.append e))).length) added

private def cachedAct (H : Hash α D) (st : CachedState α D × Cost.UpdateCosts)
    (a : Cost.Action α) : CachedState α D × Cost.UpdateCosts :=
  (cachedAction H st.1 a, charge st.2 a)

/-- A cached pop reads the cached output and does not hash. `cachedLinkHashes`
counts the single hash call in each append of the cached implementation. -/
def meteredCachedStep (H : Hash α D) (s : CachedState α D) (e : Event α) :
    CachedState α D × Cost.UpdateCosts :=
  editWith (fun st => st.1.base) (cachedAct H) (s, ⟨0, 0, 0⟩) e

theorem meteredCachedStep_correct (H : Hash α D) {s : CachedState α D}
    (h : CacheConsistent H s) (e : Event α) :
    let run := meteredCachedStep H s e
    run.1.base = step H s.base e ∧ CacheConsistent H run.1 ∧
      run.2 = Cost.updateCosts s.base.events e := by
  let R (a : CachedState α D × Cost.UpdateCosts) (b : State α D × Cost.UpdateCosts) :=
    a.1.base = b.1 ∧ CacheConsistent H a.1 ∧ a.2 = b.2
  have same : ∀ {a b}, R a b → a.1.base = b.1 := fun related => related.1
  have action : ∀ {a b}, R a b → ∀ op, R (cachedAct H a op) (act H charge b op) := by
    intro a b related op
    obtain ⟨proj, inv⟩ := cachedAction_correct H related.2.1 op
    exact ⟨proj.trans (congrArg (fun st => applyAction H st op) related.1), inv,
      congrArg (fun n => charge n op) related.2.2⟩
  have simulated := editWith_refines R same action
    (s := (s, ⟨0,0,0⟩)) (t := (s.base, ⟨0,0,0⟩)) ⟨rfl, h, rfl⟩ e
  change R (meteredCachedStep H s e) (meteredStep H s.base e) at simulated
  rw [meteredStep_eq H h.1] at simulated
  exact simulated

end QuHash.Auth
