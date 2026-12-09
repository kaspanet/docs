import QuHash.Queue

namespace QuHash.Cost

variable {α : Type} [DecidableEq α]

/-- Operations on the two authenticated ends, in execution order. -/
inductive Action (α : Type) where
  | append (e : Event α)
  | pop (e : Event α)
  deriving Repr, DecidableEq

def runAction (q : List (Event α)) : Action α → List (Event α)
  | .append e => q ++ [e]
  | .pop _ => q.tail

def runPlan (q : List (Event α)) (p : List (Action α)) : List (Event α) :=
  p.foldl runAction q

/-- The event charged to each pop is precisely the event at the head. -/
def SafePlan (q : List (Event α)) : List (Action α) → Prop
  | [] => True
  | a :: p =>
    (match a with
     | .append _ => True
     | .pop e => q.head? = some e) ∧ SafePlan (runAction q a) p

def scanPlan : List (Event α) → List (Action α)
  | [] => []
  | e :: q =>
    if e.plus && (minusCount q e.key == 0) then [.pop e, .append e] else [.pop e]

def sweepPlan : Nat → List (Event α) → List (Action α)
  | 0, _ => []
  | k+1, q => scanPlan q ++ sweepPlan k (scan q)

def updatePlan (q : List (Event α)) (e : Event α) : List (Action α) :=
  .append e :: (if e.plus then [] else sweepPlan (min 6 (q ++ [e]).length) (q ++ [e]))

omit [DecidableEq α] in
private theorem runPlan_append (q : List (Event α)) (p r : List (Action α)) :
    runPlan q (p ++ r) = runPlan (runPlan q p) r := by simp [runPlan, List.foldl_append]

omit [DecidableEq α] in
private theorem safePlan_append (p r : List (Action α)) {q : List (Event α)}
    (hp : SafePlan q p) (hr : SafePlan (runPlan q p) r) : SafePlan q (p ++ r) := by
  induction p generalizing q with
  | nil => exact hr
  | cons a p ih => exact ⟨hp.1, ih hp.2 hr⟩

private theorem runPlan_scan (q : List (Event α)) : runPlan q (scanPlan q) = scan q := by
  cases q with
  | nil => rfl
  | cons e q =>
    by_cases h : (e.plus && (minusCount q e.key == 0)) = true <;>
      simp [scanPlan, scan, h, runPlan, runAction]

private theorem safePlan_scan (q : List (Event α)) : SafePlan q (scanPlan q) := by
  cases q with
  | nil => trivial
  | cons e q =>
    simp only [scanPlan]
    split <;> simp [SafePlan]

private theorem runPlan_sweep (k : Nat) (q : List (Event α)) :
    runPlan q (sweepPlan k q) = sweep k q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => simp only [sweepPlan, runPlan_append, runPlan_scan, ih, sweep]

private theorem scanPlan_prefix_length (q : List (Event α)) (i : Nat) :
    (runPlan q ((scanPlan q).take i)).length ≤ q.length := by
  cases q with
  | nil => simp [scanPlan, runPlan]
  | cons e q =>
    by_cases keep : (e.plus && (minusCount q e.key == 0)) = true <;>
      cases i with
      | zero => simp [runPlan]
      | succ i => cases i <;> simp [scanPlan, keep, runPlan, runAction]

private theorem sweepPlan_prefix_length (k : Nat) (q : List (Event α)) (i : Nat) :
    (runPlan q ((sweepPlan k q).take i)).length ≤ q.length := by
  induction k generalizing q i with
  | zero => simp [sweepPlan, runPlan]
  | succ k ih =>
    by_cases before : i ≤ (scanPlan q).length
    · rw [sweepPlan, List.take_append_of_le_length before]
      exact scanPlan_prefix_length q i
    · rw [sweepPlan, List.take_append_eq_append_take, List.take_of_length_le (by omega),
        runPlan_append, runPlan_scan]
      apply Nat.le_trans (ih _ _)
      simpa [List.take_length, runPlan_scan] using scanPlan_prefix_length q (scanPlan q).length

/-- Every intermediate length, including between a pop and a rotation,
is bounded by the length immediately after the single initial append. -/
theorem updatePlan_prefix_length (q : List (Event α)) (e : Event α) (i : Nat) :
    (runPlan q ((updatePlan q e).take i)).length ≤ q.length + 1 := by
  cases i with
  | zero => simp [runPlan]
  | succ i =>
    cases he : e.plus with
    | true => simp [updatePlan, he, runPlan, runAction]
    | false =>
      simpa only [updatePlan, he, Bool.false_eq_true, if_false, List.take_succ_cons,
        runPlan, List.foldl_cons, runAction, List.length_append, List.length_cons, List.length_nil]
        using sweepPlan_prefix_length (min 6 (q ++ [e]).length) (q ++ [e]) i

private theorem safePlan_sweep (k : Nat) (q : List (Event α)) : SafePlan q (sweepPlan k q) := by
  induction k generalizing q with
  | zero => trivial
  | succ k ih =>
    apply safePlan_append _ _ (safePlan_scan _)
    simpa only [runPlan_scan] using ih (scan q)

theorem runPlan_update (q : List (Event α)) (e : Event α) :
    runPlan q (updatePlan q e) = update q e := by
  cases h : e.plus with
  | false =>
    simp only [updatePlan, update, updateWithBudget, h, Bool.false_eq_true, if_false]
    exact runPlan_sweep _ _
  | true => simp [updatePlan, update, h, runPlan, runAction]

theorem safePlan_update (q : List (Event α)) (e : Event α) : SafePlan q (updatePlan q e) := by
  refine ⟨trivial, ?_⟩
  cases e.plus <;> simp [runAction, safePlan_sweep, SafePlan]

/-- Finite dictionary semantics: a changed count requires a single keyed
write. Zero is the default for an absent key. -/
def indexAction (index : α → Nat) : Action α → α → Nat
  | .append e, x => index x + (if e.key = x ∧ e.plus = false then 1 else 0)
  | .pop e, x => index x - (if e.key = x ∧ e.plus = false then 1 else 0)

private theorem indexAction_exact (q : List (Event α)) (a : Action α)
    (safe : match a with | .append _ => True | .pop e => q.head? = some e) :
    indexAction (minusCount q) a = minusCount (runAction q a) := by
  funext x
  cases a with
  | append e => exact (minusCount_append_event q e x).symm
  | pop e =>
    cases q with
    | nil => contradiction
    | cons f q =>
      have he : f = e := Option.some.inj safe
      subst f
      change minusCount (e :: q) x - _ = minusCount q x
      rw [minusCount_cons]
      omega

private theorem indexPlan_exact (p : List (Action α)) (q : List (Event α))
    (safe : SafePlan q p) :
    p.foldl indexAction (minusCount q) = minusCount (runPlan q p) := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    change p.foldl indexAction (indexAction (minusCount q) a) =
      minusCount (runPlan (runAction q a) p)
    rw [indexAction_exact q a safe.1, ih _ safe.2]

/-- Read the head and look up its minus count, using the maintained index.
For a plus event the index is unchanged by the pop. -/
def indexedScanPlan (index : α → Nat) : List (Event α) → List (Action α)
  | [] => []
  | e :: _ => if e.plus && (index e.key == 0) then [.pop e, .append e] else [.pop e]

private theorem indexedScanPlan_exact (q : List (Event α)) :
    indexedScanPlan (minusCount q) q = scanPlan q := by
  cases q with
  | nil => rfl
  | cons e q => cases he : e.plus <;> simp [indexedScanPlan, scanPlan, minusCount_cons, he]

def indexedSweepPlan : Nat → List (Event α) → (α → Nat) → List (Action α)
  | 0, _, _ => []
  | k+1, q, index =>
    let p := indexedScanPlan index q
    p ++ indexedSweepPlan k (runPlan q p) (p.foldl indexAction index)

private theorem indexedSweepPlan_exact (k : Nat) (q : List (Event α)) :
    indexedSweepPlan k q (minusCount q) = sweepPlan k q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    simp only [indexedSweepPlan, indexedScanPlan_exact, indexPlan_exact _ _ (safePlan_scan q),
      runPlan_scan, ih, sweepPlan]

/-- Read the cached length once and use the updated dictionary in each scan.
No traversal is needed to construct the schedule in the FIFO/dictionary model. -/
def indexedUpdatePlan (q : List (Event α)) (length : Nat) (index : α → Nat)
    (e : Event α) : List (Action α) :=
  .append e :: (if e.plus then [] else indexedSweepPlan (min 6 (length+1)) (q ++ [e])
    (indexAction index (.append e)))

theorem indexedUpdatePlan_exact (q : List (Event α)) (e : Event α) :
    indexedUpdatePlan q q.length (minusCount q) e = updatePlan q e := by
  have index := indexAction_exact q (.append e) trivial
  change indexAction (minusCount q) (.append e) = minusCount (q ++ [e]) at index
  simp [indexedUpdatePlan, updatePlan, index, indexedSweepPlan_exact]

def popCount : List (Action α) → Nat
  | [] => 0
  | .pop _ :: p => popCount p + 1
  | .append _ :: p => popCount p

def appendCount : List (Action α) → Nat
  | [] => 0
  | .pop _ :: p => appendCount p
  | .append _ :: p => appendCount p + 1

omit [DecidableEq α] in
private theorem counts_length (p : List (Action α)) :
    p.length = popCount p + appendCount p := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp only [List.length_cons, popCount, appendCount, ih] <;> omega

omit [DecidableEq α] in
private theorem popCount_append (p r : List (Action α)) :
    popCount (p ++ r) = popCount p + popCount r := by
  induction p with
  | nil => simp [popCount]
  | cons a p ih => cases a <;> simp [popCount, ih, Nat.add_right_comm]

omit [DecidableEq α] in
private theorem appendCount_append (p r : List (Action α)) :
    appendCount (p ++ r) = appendCount p + appendCount r := by
  induction p with
  | nil => simp [appendCount]
  | cons a p ih => cases a <;> simp [appendCount, ih, Nat.add_right_comm]

/-- Each scheduled inspection pops one entry. If it rotates that entry, it
appends exactly one copy. The sweep length is fixed before scanning starts. -/
private theorem sweepCounts (k : Nat) (q : List (Event α)) (hk : k ≤ q.length) :
    popCount (sweepPlan k q) = k ∧ appendCount (sweepPlan k q) ≤ k := by
  induction k generalizing q with
  | zero => simp [sweepPlan, popCount, appendCount]
  | succ k ih =>
    cases q with
    | nil => simp at hk
    | cons e q =>
      have hk' : k ≤ q.length := by simpa using hk
      by_cases keep : (e.plus && (minusCount q e.key == 0)) = true
      · have ⟨hp, ha⟩ := ih (q ++ [e]) (by simp; omega)
        simp only [sweepPlan, scanPlan, scan, if_pos keep, popCount_append, appendCount_append,
          popCount, appendCount, hp]
        omega
      · have ⟨hp, ha⟩ := ih q hk'
        simp only [sweepPlan, scanPlan, scan, if_neg keep, popCount_append, appendCount_append,
          popCount, appendCount, hp]
        omega

theorem updatePops (q : List (Event α)) (e : Event α) :
    popCount (updatePlan q e) = if e.plus then 0 else min 6 (q ++ [e]).length := by
  cases he : e.plus with
  | true => simp [updatePlan, popCount, he]
  | false =>
    simpa [updatePlan, popCount, he] using
      (sweepCounts (min 6 (q ++ [e]).length) (q ++ [e]) (Nat.min_le_right ..)).1

/-- Counts in the paper's dictionary-operation model. A minus changes its
count with a lookup and a write/erase; a popped plus queries the count once.
Charging a minus twice also covers an absent key on insertion. -/
def dictionaryOps : List (Action α) → Nat
  | [] => 0
  | .append e :: p => (if e.plus then 0 else 2) + dictionaryOps p
  | .pop e :: p => (if e.plus then 1 else 2) + dictionaryOps p

omit [DecidableEq α] in
private theorem dictionaryOps_le (p : List (Action α)) :
    dictionaryOps p ≤ 2 * p.length := by
  induction p with
  | nil => simp [dictionaryOps]
  | cons a p ih =>
    cases a with
    | append e => cases h : e.plus <;> simp [dictionaryOps, h] <;> omega
    | pop e => cases h : e.plus <;> simp [dictionaryOps, h] <;> omega

structure UpdateCosts where
  linkHashes : Nat
  cachedLinkHashes : Nat
  dictionaryOps : Nat
  deriving Repr, DecidableEq

/-- The optional legality check and live-set update may cost two additional
dictionary operations. Publishing a digest costs one additional root hash. -/
def updateCosts (q : List (Event α)) (e : Event α) : UpdateCosts :=
  let p := updatePlan q e
  ⟨p.length, appendCount p, dictionaryOps p⟩

/-- Of the k inspections, r are rotations. The initial append incurs one
additional link evaluation in both variants. -/
theorem exactDelete (q : List (Event α)) (e : Event α) (he : e.plus = false) :
    let k := min 6 (q ++ [e]).length
    let r := appendCount (sweepPlan k (q ++ [e]))
    r ≤ k ∧ (updateCosts q e).linkHashes = 1 + k + r ∧
      (updateCosts q e).cachedLinkHashes = 1 + r := by
  dsimp only
  have ⟨hp, ha⟩ := sweepCounts (min 6 (q ++ [e]).length) (q ++ [e]) (Nat.min_le_right ..)
  have hl := counts_length (sweepPlan (min 6 (q ++ [e]).length) (q ++ [e]))
  simp only [updateCosts, updatePlan, he, Bool.false_eq_true, if_false, List.length_cons, appendCount]
  omega

theorem exactInsert (q : List (Event α)) (e : Event α) (he : e.plus = true) :
    updateCosts q e = ⟨1, 1, 0⟩ := by simp [updateCosts, updatePlan, he, appendCount, dictionaryOps]

theorem worstCaseUpdate (q : List (Event α)) (e : Event α) :
    (updateCosts q e).linkHashes ≤ 13 ∧ (updateCosts q e).cachedLinkHashes ≤ 7 ∧
      (updateCosts q e).dictionaryOps ≤ 26 := by
  have hd := dictionaryOps_le (updatePlan q e)
  change (updateCosts q e).dictionaryOps ≤ 2 * (updateCosts q e).linkHashes at hd
  cases he : e.plus with
  | true => rw [exactInsert q e he]; decide
  | false =>
    have ⟨hr, hl, hc⟩ := exactDelete q e he
    have hk := Nat.min_le_left 6 (q ++ [e]).length
    omega

/-- Inserting seven distinct keys and deleting the seventh attains both
bounds, since all six inspected insertions rotate to the tail. -/
theorem attained_update_bounds :
    let inserts : List (Event Nat) := (List.range 7).map (fun x => ⟨x, true⟩)
    let q := inserts.foldl update []
    let cost := updateCosts q ⟨6, false⟩
    live q 6 = true ∧ cost.linkHashes = 13 ∧ cost.cachedLinkHashes = 7 := by decide

/-- A representation with one word per hash, two per event (key and sign).
The copy count below treats an event as one fixed-size record. -/
def openingWords (events : Nat) := 1 + 2 * events
def openingCopies (events : Nat) := 1 + events

/-- Number of last-sign and minus-count dictionary operations during the
single import pass. A lookup and write update the last-sign table. A minus
also causes one lookup and write to its count. -/
def importEventDictOps (e : Event α) : Nat := if e.plus then 2 else 4

def importDictOps : List (Event α) → Nat
  | [] => 0
  | e :: q => importEventDictOps e + importDictOps q

omit [DecidableEq α] in
private theorem importDictOps_le (q : List (Event α)) : importDictOps q ≤ 4 * q.length := by
  induction q with
  | nil => simp [importDictOps]
  | cons e q ih => cases he : e.plus <;> simp [importDictOps, importEventDictOps, he] <;> omega

/-- One cell per key with a strictly positive count. The recursive enumeration
stores a key once, regardless of the number of occurrences. -/
def minusKeys : List (Event α) → List α
  | [] => []
  | e :: q =>
    let ks := minusKeys q
    if e.plus = false ∧ e.key ∉ ks then e.key :: ks else ks

theorem minusKeys_nodup (q : List (Event α)) : (minusKeys q).Nodup := by
  induction q with
  | nil => simp [minusKeys]
  | cons e q ih =>
    simp only [minusKeys]
    split
    · next h => exact List.nodup_cons.mpr ⟨h.2, ih⟩
    · exact ih

theorem minusKeys_spec (q : List (Event α)) (x : α) :
    x ∈ minusKeys q ↔ 0 < minusCount q x := by
  induction q with
  | nil => simp [minusKeys, minusCount, signs]
  | cons e q ih =>
    simp only [minusKeys, minusCount_cons]
    by_cases hx : e.key = x
    · subst x
      by_cases hp : e.plus = false <;> by_cases hm : e.key ∈ minusKeys q <;>
        simp_all <;> omega
    · have hx' : x ≠ e.key := Ne.symm hx
      split <;> simp_all <;> omega

theorem minusKeys_length (q : List (Event α)) : (minusKeys q).length ≤ q.length := by
  induction q with
  | nil => simp [minusKeys]
  | cons e q ih => simp only [minusKeys]; split <;> simp <;> omega

theorem count_le_length (q : List (Event α)) (x : α) : minusCount q x ≤ q.length := by
  induction q with
  | nil => simp [minusCount, signs]
  | cons e q ih => rw [minusCount_cons]; split <;> simp <;> omega

/-- The representation has a head, a tail, a length, one record per queue
entry, one per positive minus count, and optionally one per live key. A record
budget of W words accommodates FIFO links, a cached endpoint, and dictionary
overhead under the linear-space dictionary assumption. -/
def retainedWordBudget (maxRecordWords : Nat) (q : List (Event α)) (n : Nat) :=
  maxRecordWords * (3 + q.length + (minusKeys q).length + n)

/-- An explicit linear envelope. Import also copies at most L events and
may iterate the at most L last-sign records once to materialize the result. -/
theorem linearCosts (q : List (Event α)) (n W : Nat) (space : q.length ≤ 2*n + 2) :
    openingWords q.length ≤ 5*(n+1) ∧ openingCopies q.length ≤ 3*(n+1) ∧
    q.length + 1 ≤ 3*(n+1) ∧ importDictOps q ≤ 8*(n+1) ∧
    retainedWordBudget W q n ≤ (7*W)*(n+1) := by
  have hk := minusKeys_length q
  have hd := importDictOps_le q
  have hrecords : 3 + q.length + (minusKeys q).length + n ≤ 7*(n+1) := by omega
  have hw := Nat.mul_le_mul_left W hrecords
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold openingWords; omega
  · unfold openingCopies; omega
  · omega
  · omega
  · simpa [retainedWordBudget, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hw

/-- Linear opening, import, and storage bounds using the paper's sharp
two-to-one queue length bound. -/
theorem costs_of_queue_length (q : List (Event α)) (n W : Nat) (space : q.length ≤ 2*n) :
    openingWords q.length ≤ 1 + 4*n ∧ openingCopies q.length ≤ 1 + 2*n ∧
    q.length + 1 ≤ 1 + 2*n ∧ importDictOps q ≤ 8*n ∧
    retainedWordBudget W q n ≤ W * (3 + 5*n) := by
  have keys := minusKeys_length q
  have dict := importDictOps_le q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold openingWords
    omega
  · unfold openingCopies
    omega
  · omega
  · omega
  · exact Nat.mul_le_mul_left W (by omega)

/-- Length-field width even immediately after the transient append. Keys in
the λ-bit universe give at most 2^λ live elements. -/
theorem transientLength_fits (bits n L : Nat) (cardBound : n ≤ 2^bits) (space : L ≤ 2*n+2) :
    L+1 < 2^(bits+3) := by
  have powPos (k : Nat) : 0 < 2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have pos := powPos bits
  rw [Nat.pow_add]
  change L+1 < 2^bits * 8
  omega

end QuHash.Cost
