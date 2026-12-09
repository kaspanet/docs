import QuHash.SpaceBridge

namespace QuHash.Passes

open Bridge

/-- The FIFO pass construction uses only the distinction between live
and obsolete entries. A concrete history is recovered by choosing fresh
natural-number keys for the insertions. -/
def mask (q : List (Event Nat)) : List Bool := (tags q).map Option.isSome

def clean (budget : Nat) (q : List Bool) : List Bool :=
  q.drop budget ++ (q.take budget).filter id

def delete (budget : Nat) (front back : List Bool) : List Bool :=
  clean budget (front ++ false :: back ++ [false])

inductive Edit (budget : Nat) : List Bool → Bool → List Bool → Prop where
  | insert (q : List Bool) : Edit budget q false (q ++ [true])
  | delete (front back : List Bool) :
      Edit budget (front ++ true :: back) true (delete budget front back)

abbrev Runs (budget : Nat) (a b : List Bool) :=
  ∃ edits, Space.Path (Edit budget) a edits b

private theorem compose {budget a b c} (first : Runs budget a b) (rest : Runs budget b c) :
    Runs budget a c := by
  obtain ⟨es, before⟩ := first
  obtain ⟨fs, after_⟩ := rest
  induction after_ with
  | nil => exact ⟨es, before⟩
  | snoc _ edit ih =>
    obtain ⟨gs, h⟩ := ih
    exact ⟨_ , .snoc h edit⟩

private theorem one {budget a d b} (h : Edit budget a d b) : Runs budget a b :=
  ⟨[d], .snoc (.nil a) h⟩

private theorem exists_unused (q : List (Event Nat)) : ∃ key, key ∉ q.map Event.key := by
  have bound (l : List Nat) : ∃ k, ∀ x ∈ l, x < k := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x xs ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨max (x + 1) k, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | ht
      · omega
      · have := hk y ht
        omega
  obtain ⟨k, hk⟩ := bound (q.map Event.key)
  exact ⟨k, fun h => Nat.lt_irrefl _ (hk k h)⟩

private theorem mask_clean (q : List (Option Nat)) (k : Nat) :
    (cleanMany (min k q.length) q).map Option.isSome = clean k (q.map Option.isSome) := by
  have h := cleanMany_prefix (q.take k) (q.drop k)
  rw [List.take_append_drop, List.length_take] at h
  rw [h]
  unfold clean
  simp [← List.map_take, ← List.map_drop, List.filter_map, Function.comp_def]

private theorem lift_step {budget a d b} (edit : Edit budget a d b)
    {q : List (Event Nat)} (hq : valid q) (represents : mask q = a) :
    ∃ q', StepWithBudget budget q d q' ∧ mask q' = b ∧ valid q' := by
  cases edit with
  | insert a =>
    obtain ⟨x, unused⟩ := exists_unused q
    let event : Event Nat := ⟨x, true⟩
    have allowed : legal q event := live_of_absent unused
    have absent : some x ∉ tags q := fun h => unused (tag_source h)
    refine ⟨updateWithBudget budget q event, ⟨event, rfl, hq, allowed, rfl⟩, ?_,
      updateWithBudget_valid budget hq allowed⟩
    simp [event, mask, updateWithBudget, tags_append, clear_absent _ _ absent, fresh,
      ← represents]
  | delete front back =>
    obtain ⟨left, tail, split, leftMask, tailMask⟩ :=
      List.map_eq_append_iff.mp represents
    obtain ⟨tag, right, shape, ht, rightMask⟩ := List.map_eq_cons_iff.mp tailMask
    have picked : ∃ x, tag = some x := by cases tag <;> simp_all
    obtain ⟨x, rfl⟩ := picked
    subst tail
    have liveKey : live q x = true := (mem_keys_iff q x).mp
      ((mem_keys_tag q x).mpr (by simp [split]))
    let event : Event Nat := ⟨x, false⟩
    have allowed : legal q event := liveKey
    have unique := one_tag q x
    rw [split] at unique
    simp at unique
    have al : some x ∉ left := List.count_eq_zero.mp (by omega)
    have ar : some x ∉ right := List.count_eq_zero.mp (by omega)
    have cleared : tags (q ++ [event]) = left ++ none :: right ++ [none] := by
      simp [event, tags_append, split, clear_absent _ _ al, clear_absent _ _ ar,
        clear, fresh]
    refine ⟨updateWithBudget budget q event, ⟨event, rfl, hq, allowed, rfl⟩, ?_,
      updateWithBudget_valid budget hq allowed⟩
    have hv := append_valid hq allowed
    change (tags (sweep (min budget (q ++ [event]).length) (q ++ [event]))).map
      Option.isSome = _
    rw [tags_sweep _ hv, ← tags_length (q ++ [event]), mask_clean, cleared]
    simp [delete, leftMask, rightMask]

/-- Every mask history is a legal FIFO history over an unbounded key
universe. In particular all insertions can use unused natural keys. -/
theorem concrete_history {budget shape} (h : Runs budget [] shape) :
    ∃ q ds, Space.Path (StepWithBudget budget) ([] : List (Event Nat)) ds q ∧ mask q = shape := by
  obtain ⟨es, path⟩ := h
  suffices ∃ q, Space.Path (StepWithBudget budget) ([] : List (Event Nat)) es q ∧
      mask q = shape ∧ valid q by
    obtain ⟨q, run, shaped, _⟩ := this
    exact ⟨q, es, run, shaped⟩
  induction path with
  | nil => exact ⟨[], .nil [], rfl, valid_empty⟩
  | snoc _ edit ih =>
    obtain ⟨q, run, shaped, hv⟩ := ih
    obtain ⟨q', step, next, validNext⟩ := lift_step edit hv shaped
    exact ⟨q', .snoc run step, next, validNext⟩

@[simp] theorem mask_length (q : List (Event Nat)) : (mask q).length = q.length := by
  simp [mask]

@[simp] theorem mask_live (q : List (Event Nat)) : (mask q).count true = size q := by
  unfold mask size keys
  generalize tags q = ts
  induction ts with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

/-- Deleting a live entry loses one unit of population and at most
`budget - 1` positions from the queue. -/
theorem delete_counts (budget : Nat) (front back : List Bool) :
    (delete budget front back).count true + 1 = (front ++ true :: back).count true ∧
    (front ++ true :: back).length + 1 ≤ (delete budget front back).length + budget := by
  let q := front ++ false :: back ++ [false]
  have split := congrArg (List.count true) (List.take_append_drop budget q)
  simp only [List.count_append] at split
  have survives (xs : List Bool) : (xs.filter id).count true = xs.count true := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [ih]
  refine ⟨?_, ?_⟩
  · change (clean budget q).count true + 1 = _
    simp only [clean,
      List.count_append, survives]
    simp [q] at split ⊢
    omega
  · have remaining : (q.drop budget).length = q.length - budget := List.length_drop
    have bound : (q.drop budget).length ≤ (clean budget q).length := by simp [clean]
    change (front ++ true :: back).length + 1 ≤ (clean budget q).length + budget
    simp only [List.length_append, List.length_cons]
    have qlen : q.length = front.length + back.length + 2 := by simp [q]; omega
    rw [qlen] at remaining
    omega

theorem delete_down {budget q : _} (left : Nat)
    (enough : left < (q : List Bool).count true) :
    ∃ r, Runs budget q r ∧ r.count true + left = q.count true ∧
      q.length + left ≤ r.length + budget * left := by
  induction left generalizing q with
  | zero => exact ⟨q, ⟨[], .nil q⟩, by simp, by simp⟩
  | succ left ih =>
    have present : true ∈ q := by
      by_cases member : true ∈ q
      · exact member
      · have := List.count_eq_zero.mpr member
        omega
    obtain ⟨a,b,rfl⟩ := List.append_of_mem present
    have counts := delete_counts budget a b
    obtain ⟨r, steps, population, length⟩ := ih (q := delete budget a b) (by omega)
    refine ⟨r, compose (one (.delete a b)) steps, by omega, ?_⟩
    rw [Nat.mul_succ]
    omega

private def spendOne : List Bool → List Bool
  | [] => []
  | true :: xs => false :: xs
  | false :: xs => false :: spendOne xs

private def spend : Nat → List Bool → List Bool
  | 0, xs => xs
  | n+1, xs => spend n (spendOne xs)

private theorem pick_first {xs : List Bool} (positive : 0 < xs.count true) :
    ∃ left right, xs = left ++ true :: right ∧ spendOne xs = left ++ false :: right := by
  induction xs with
  | nil => simp at positive
  | cons x xs ih =>
    cases x with
    | true => exact ⟨[], xs, rfl, rfl⟩
    | false =>
      obtain ⟨left, right, shaped, spent⟩ := ih (by simpa using positive)
      exact ⟨false :: left, right, by rw [shaped]; rfl, by rw [spendOne, spent]; rfl⟩

private theorem spent_once {xs : List Bool} (positive : 0 < xs.count true) :
    (spendOne xs).count true + 1 = xs.count true ∧ (spendOne xs).length = xs.length := by
  obtain ⟨left, right, shaped, spent⟩ := pick_first positive
  rw [spent, shaped]
  simp
  omega

private theorem spent {xs : List Bool} {w : Nat} (enough : w ≤ xs.count true) :
    (spend w xs).count true + w = xs.count true ∧ (spend w xs).length = xs.length := by
  induction w generalizing xs with
  | zero => simp [spend]
  | succ w ih =>
    have first := spent_once (xs := xs) (by omega)
    have rest := ih (xs := spendOne xs) (by omega)
    exact ⟨by rw [spend]; omega, by rw [spend, rest.2, first.2]⟩

private def output (budget : Nat) : Nat → List Bool → List Bool
  | 0, _ => []
  | w+1, q => (false :: (q.take budget).filter id) ++ output budget w (q.drop budget)

private theorem clean_from {head tail : List Bool} (len : head.length = budget) :
    clean budget (head ++ tail) = tail ++ head.filter id := by
  rw [← len]
  simp [clean]

/-- A batch scans only its original entries. The elements it spends are
already behind the part being scanned. -/
private theorem batch {budget w : Nat} (head middle bank tail : List Bool)
    (len : head.length = budget * w) (enough : w ≤ bank.count true) :
    Runs budget (head ++ middle ++ bank ++ tail)
      (middle ++ spend w bank ++ tail ++ output budget w head) := by
  induction w generalizing head bank tail with
  | zero =>
    have empty : head = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst head
    simpa [spend, output] using
      (show Runs budget (middle ++ bank ++ tail) (middle ++ bank ++ tail) from
        ⟨[], .nil _⟩)
  | succ w ih =>
    let first := head.take budget
    let rest := head.drop budget
    have split : first ++ rest = head := List.take_append_drop _ _
    have bounds : budget ≤ head.length := by rw [len, Nat.mul_succ]; omega
    have firstLen : first.length = budget := by simp [first, Nat.min_eq_left bounds]
    have restLen : rest.length = budget * w := by simp [rest, len, Nat.mul_succ]
    obtain ⟨left, right, shape, mark⟩ := pick_first (xs := bank) (by omega)
    have firstEdit : Runs budget (head ++ middle ++ bank ++ tail)
        (rest ++ middle ++ spendOne bank ++ (tail ++ (false :: first.filter id))) := by
      have step := one (Edit.delete (budget := budget) (head ++ middle ++ left) (right ++ tail))
      have changed : delete budget (head ++ middle ++ left) (right ++ tail) =
          rest ++ middle ++ spendOne bank ++ (tail ++ (false :: first.filter id)) := by
        unfold delete
        have shape' : ((head ++ middle ++ left) ++ false :: (right ++ tail) ++ [false]) =
            first ++ (rest ++ middle ++ spendOne bank ++ tail ++ [false]) := by
          simp only [mark, ← split, List.append_assoc, List.cons_append]
        rw [shape', clean_from firstLen]
        simp [List.append_assoc]
      rw [changed] at step
      have spentShape : spendOne (left ++ true :: right) = left ++ false :: right := by
        rw [← shape, mark]
      simpa [shape, mark, spentShape, List.append_assoc] using step
    have next := ih rest (spendOne bank) (tail ++ (false :: first.filter id)) restLen
      (by have h := spent_once (xs := bank) (by omega); omega)
    have joined := compose firstEdit next
    simpa [spend, output, first, rest, List.append_assoc] using joined

private theorem filter_true (xs : List Bool) :
    (xs.filter id).length = xs.count true ∧ (xs.filter id).count true = xs.count true := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases x <;> simp [ih.1, ih.2]

private theorem output_counts (head : List Bool) (size : head.length = budget * w) :
    (output budget w head).length = w + head.count true ∧
    (output budget w head).count true = head.count true := by
  induction w generalizing head with
  | zero =>
    simp [output, List.length_eq_zero_iff.mp (by simpa using size)]
  | succ w ih =>
    have restLen : (head.drop budget).length = budget * w := by simp [size, Nat.mul_succ]
    have rest := ih (head.drop budget) restLen
    have count := congrArg (List.count true) (List.take_append_drop budget head)
    simp only [List.count_append] at count
    have kept := filter_true (head.take budget)
    simp [output, kept.1, kept.2, rest.1, rest.2]
    omega

private theorem insert_many (budget : Nat) (q : List Bool) (n : Nat) :
    Runs budget q (q ++ List.replicate n true) := by
  induction n with
  | zero => simpa using (show Runs budget q q from ⟨[], .nil q⟩)
  | succ n ih =>
    have step := compose ih (one (Edit.insert _))
    simpa [List.append_assoc, List.replicate_succ'] using step

private def copies (p : List Bool) (n : Nat) : List Bool := (List.replicate n p).flatten

@[simp] private theorem copies_zero (p : List Bool) : copies p 0 = [] := rfl

private theorem copies_succ (p : List Bool) (n : Nat) :
    copies p (n+1) = p ++ copies p n := by simp [copies, List.replicate_succ]

@[simp] private theorem length_copies (p : List Bool) (n : Nat) :
    (copies p n).length = n * p.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [copies_succ, ih, Nat.succ_mul, Nat.add_comm]

@[simp] private theorem live_copies (p : List Bool) (n : Nat) :
    (copies p n).count true = n * p.count true := by
  induction n with
  | zero => simp
  | succ n ih => simp [copies_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem copies_add (p : List Bool) (i j : Nat) :
    copies p (i+j) = copies p i ++ copies p j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add, copies_succ, ih, copies_succ, List.append_assoc]

private theorem copies_mul (p : List Bool) (i j : Nat) :
    copies p (i*j) = copies (copies p j) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul, Nat.add_comm (i*j) j, copies_add, ih, copies_succ]

/-- Spend the live entries of the preceding batch, leaving its pattern
behind as part of the group output. -/
private theorem continue_batches {budget w : Nat} (p rest pad : List Bool) (B : Nat)
    (len : p.length = budget*w) (enough : w ≤ p.count true) :
    let out := output budget w p
    Runs budget (copies p B ++ rest ++ pad ++ out)
      (rest ++ pad ++ copies (spend w out) B ++ out) := by
  dsimp only
  let out := output budget w p
  induction B generalizing pad with
  | zero => simpa [copies] using (show Runs budget (rest ++ pad ++ out) _ from ⟨[], .nil _⟩)
  | succ B ih =>
    have concat : copies p (B+1) = p ++ copies p B := by simp [copies, List.replicate_succ]
    have nonempty := (output_counts p len).2
    have next := batch (budget := budget) (w := w) p (copies p B ++ rest ++ pad) out [] len
      (by change w ≤ (output budget w p).count true; omega)
    have next' : Runs budget (copies p (B+1) ++ rest ++ pad ++ out)
        (copies p B ++ rest ++ (pad ++ spend w out) ++ out) := by
      simpa [concat, out, List.append_assoc] using next
    have step := compose next' (ih (pad ++ spend w out))
    have done : copies (spend w out) (B+1) = spend w out ++ copies (spend w out) B := by
      simp [copies, List.replicate_succ]
    simpa [done, out, List.append_assoc] using step

/-- The exact repeated output pattern of one group. There are `B+1`
batches in the group. -/
private def groupOutput (budget w B : Nat) (batch : List Bool) : List Bool :=
  List.replicate w false ++ copies (spend w (output budget w batch)) B ++ output budget w batch

private theorem run_group {budget w : Nat} (p rest pad : List Bool) (B : Nat)
    (len : p.length = budget*w) (enough : w ≤ p.count true) :
    Runs budget (copies p (B+1) ++ rest ++ pad)
      (rest ++ pad ++ groupOutput budget w B p) := by
  have start := insert_many budget (copies p (B+1) ++ rest ++ pad) w
  have split : copies p (B+1) = p ++ copies p B := by simp [copies, List.replicate_succ]
  have first := batch (budget := budget) (w := w) p (copies p B ++ rest ++ pad)
      (List.replicate w true) [] len (by simp)
  have spentAll : spend w (List.replicate w true) = List.replicate w false := by
    have h := spent (xs := List.replicate w true) (w := w) (by simp)
    have equal := List.eq_replicate_of_mem (l := spend w (List.replicate w true))
      (a := false) (by
        intro x mem
        cases x with
        | false => rfl
        | true =>
          have zero : (spend w (List.replicate w true)).count true = 0 := by
            simp at h
            omega
          exact False.elim (List.count_eq_zero.mp zero mem))
    simpa [h.2] using equal
  have first' : Runs budget (copies p (B+1) ++ rest ++ pad ++ List.replicate w true)
      (copies p B ++ rest ++ (pad ++ List.replicate w false) ++ output budget w p) := by
    simpa [split, List.append_assoc, spentAll] using first
  have joined := compose (compose start first')
    (continue_batches p rest (pad ++ List.replicate w false) B len enough)
  simpa [groupOutput, List.append_assoc] using joined

private theorem pass_run {budget : Nat} (pattern : List Bool) (B groups : Nat)
    (enough : pattern.length ≤ budget * pattern.count true) :
    Runs budget (copies pattern (groups * ((B+1) * budget)))
      (copies (groupOutput budget pattern.length B (copies pattern budget)) groups) := by
  let p := copies pattern budget
  let w := pattern.length
  let new := groupOutput budget w B p
  rw [copies_mul, copies_mul]
  suffices run : ∀ groups pad, Runs budget (copies (copies p (B+1)) groups ++ pad)
      (pad ++ copies new groups) by simpa using run groups []
  intro n pad
  induction n generalizing pad with
  | zero => simpa [copies] using (show Runs budget pad pad from ⟨[], .nil _⟩)
  | succ n ih =>
    have start := run_group (budget := budget) (w := w) p (copies (copies p (B+1)) n) pad B
      (by simp [p,w]) (by simpa [p,w] using enough)
    have joined := compose (by simpa [new, List.append_assoc] using start)
      (ih (pad ++ new))
    simpa [copies_succ, List.append_assoc] using joined

private theorem pass_counts {budget : Nat} (pattern : List Bool) (B : Nat)
    (enough : pattern.length ≤ budget * pattern.count true) :
    let next := groupOutput budget pattern.length B (copies pattern budget)
    next.length = pattern.length + (B+1) * (pattern.length + budget * pattern.count true) ∧
      next.count true = budget * pattern.count true + B * (budget * pattern.count true - pattern.length) := by
  let p := copies pattern budget
  let w := pattern.length
  have h := output_counts (budget := budget) (w := w) p (by simp [p,w])
  have c := spent (w := w) (xs := output budget w p) (by simpa [h.2, p, w] using enough)
  have count : (spend w (output budget w p)).count true = p.count true - w := by omega
  constructor
  · simp [groupOutput, c.2, h.1, p, w, Nat.succ_mul, Nat.add_assoc]
  · simp [groupOutput, count, h.2, p, w, List.count_replicate, Nat.add_comm]

/-- A pattern that a legal history can repeat any number of times. -/
def Repeatable (budget : Nat) (pattern : List Bool) : Prop :=
  ∀ n, Runs budget [] (copies pattern n)

theorem repeatable_singleton (budget : Nat) : Repeatable budget [true] := by
  intro n
  simpa [copies, List.flatten_replicate_singleton] using insert_many budget [] n

theorem repeatable_pass {budget pattern} (repeatable : Repeatable budget pattern) (B : Nat)
    (enough : pattern.length ≤ budget * pattern.count true) :
    ∃ next : List Bool, Repeatable budget next ∧
      next.length = pattern.length + (B+1) * (pattern.length + budget * pattern.count true) ∧
      next.count true = budget * pattern.count true + B * (budget * pattern.count true - pattern.length) := by
  -- All groups use the same deterministic output pattern.
  let next := groupOutput budget pattern.length B (copies pattern budget)
  refine ⟨next, ?_, ?_, ?_⟩
  · intro n
    apply compose (repeatable (n * ((B+1)*budget)))
    exact (pass_run pattern B n enough)
  · exact (pass_counts pattern B enough).1
  · exact (pass_counts pattern B enough).2

private def dimensions (budget B : Nat) : Nat → Nat × Nat
  | 0 => (1, 1)
  | passes+1 =>
    let (w,a) := dimensions budget B passes
    (w + (B+1) * (w + budget*a), budget*a + B * (budget*a - w))

private theorem realize_dimensions (budget B passes : Nat)
    (allowed : ∀ i < passes, (dimensions budget B i).1 ≤ budget * (dimensions budget B i).2) :
    ∃ p, Repeatable budget p ∧
      p.length = (dimensions budget B passes).1 ∧
      p.count true = (dimensions budget B passes).2 := by
  induction passes with
  | zero => exact ⟨[true], repeatable_singleton budget, rfl, rfl⟩
  | succ passes ih =>
    obtain ⟨p, repeatable, len, count⟩ := ih (by intro i hi; exact allowed i (by omega))
    obtain ⟨next, ready, nextLen, nextCount⟩ := repeatable_pass repeatable B
      (by rw [len, count]; exact allowed passes (Nat.lt_succ_self _))
    exact ⟨next, ready, by simpa [dimensions, len, count] using nextLen,
      by simpa [dimensions, len, count] using nextCount⟩

private theorem can_exceed_budget_minus_one {budget : Nat} (positive : 0 < budget)
    (small : budget ≤ 5) :
    ∃ p, Repeatable budget p ∧ 0 < p.count true ∧ (budget-1) * p.count true < p.length := by
  have casesBudget : budget = 1 ∨ budget = 2 ∨ budget = 3 ∨ budget = 4 ∨ budget = 5 := by omega
  rcases casesBudget with rfl | rfl | rfl | rfl | rfl
  · exact ⟨[true], repeatable_singleton 1, by decide, by decide⟩
  · obtain ⟨p, hp, len, count⟩ := realize_dimensions 2 100 1 (by
      intro i hi
      have : i = 0 := by omega
      subst i
      decide)
    exact ⟨p, hp, by rw [count]; decide, by rw [count, len]; decide⟩
  · obtain ⟨p, hp, len, count⟩ := realize_dimensions 3 100 2 (by
      intro i hi; have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide)
    exact ⟨p, hp, by rw [count]; decide, by rw [count, len]; decide⟩
  · obtain ⟨p, hp, len, count⟩ := realize_dimensions 4 100 3 (by
      intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide)
    exact ⟨p, hp, by rw [count]; decide, by rw [count, len]; decide⟩
  · obtain ⟨p, hp, len, count⟩ := realize_dimensions 5 100 7 (by
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    exact ⟨p, hp, by rw [count]; decide, by rw [count, len]; decide⟩

/-- Budgets one through five allow arbitrarily long queues even
for a singleton live set. The history is concrete, with natural keys. -/
theorem singleton_unbounded {budget : Nat} (positive : 0 < budget) (small : budget ≤ 5)
    (M : Nat) :
    ∃ q ds, Space.Path (StepWithBudget budget) ([] : List (Event Nat)) ds q ∧
      size q = 1 ∧ M < q.length := by
  obtain ⟨pattern, repeatable, livePos, large⟩ := can_exceed_budget_minus_one positive small
  let m := M + 1
  let q := copies pattern m
  let n := q.count true
  have npos : 0 < n := by
    dsimp [n, q]
    rw [live_copies]
    exact Nat.mul_pos (by omega) livePos
  obtain ⟨r, shrunk, liveR, retained⟩ := delete_down (budget := budget) (q := q)
    (n-1) (by omega)
  obtain ⟨events, ds, path, shape⟩ := concrete_history (compose (repeatable m) shrunk)
  have len : events.length = r.length := by rw [← mask_length events, shape]
  have count : size events = r.count true := by rw [← mask_live events, shape]
  have gain := Nat.mul_le_mul_left m (show (budget-1) * pattern.count true + 1 ≤
    pattern.length by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm m (budget-1),
    ← live_copies, ← length_copies] at gain
  change (budget-1) * n + m ≤ q.length at gain
  have reduced := Nat.mul_le_mul_left (budget-1) (Nat.sub_le n 1)
  rw [← show (budget - 1) + 1 = budget by omega, Nat.add_mul, Nat.one_mul] at retained
  exact ⟨events, ds, path, by omega, by omega⟩

private theorem cross_limit {k den step target outDen w a : Nat}
    (current : step * a ≤ den * w) (population : 0 < a)
    (allowed : w ≤ k * a)
    (improves : target * (k * den) < (target+outDen) * step + outDen * (k*den)) :
    target * (k * a - w) < outDen * (w + k*a) := by
  have scaled := Nat.mul_lt_mul_of_pos_right improves population
  have move := Nat.mul_le_mul_left (target+outDen) current
  have combine : den * (target * (k*a)) <
      den * ((target+outDen) * w + outDen * (k*a)) := by
    have left : den * (target * (k*a)) = (target * (k*den)) * a := by ac_rfl
    have right : den * (outDen * (k*a)) = (outDen * (k*den)) * a := by ac_rfl
    have middle : den * ((target+outDen)*w) = (target+outDen)*(den*w) := by ac_rfl
    rw [Nat.mul_add, left, right, middle]
    rw [Nat.add_mul, Nat.mul_assoc (target+outDen) step] at scaled
    omega
  have compared := Nat.lt_of_mul_lt_mul_left combine
  have diff := Nat.sub_add_cancel allowed
  have distributive := congrArg (target * ·) diff
  change target * (k*a-w+w) = target * (k*a) at distributive
  rw [Nat.mul_add] at distributive
  rw [Nat.add_mul] at compared
  rw [Nat.mul_add]
  omega

/-- A strict comparison with the limiting pass ratio can be realized by
a finite group size. -/
private theorem realize_next {k target den : Nat} {pattern : List Bool}
    (ready : Repeatable k pattern) (pop : 0 < pattern.count true) (kpos : 0 < k)
    (allowed : pattern.length ≤ k * pattern.count true)
    (strict : target * (k * pattern.count true - pattern.length) <
      den * (pattern.length + k*pattern.count true)) :
    ∃ next B, Repeatable k next ∧ 0 < next.count true ∧
      target * next.count true < den * next.length ∧
      next.length = pattern.length + (B+1) * (pattern.length + k * pattern.count true) ∧
      next.count true = k * pattern.count true + B * (k * pattern.count true - pattern.length) := by
  let n := k * pattern.count true
  let B := target * n + 1
  obtain ⟨next, rep, width, alive⟩ := repeatable_pass ready B allowed
  refine ⟨next, B, rep, ?_, ?_, width, alive⟩
  · rw [alive]
    have := Nat.mul_pos kpos pop
    omega
  · change target * (n - pattern.length) < den * (pattern.length + n) at strict
    have scaled := Nat.mul_le_mul_left B (show target * (n - pattern.length) + 1 ≤
      den * (pattern.length + n) by omega)
    rw [Nat.mul_add, Nat.mul_one] at scaled
    rw [alive, width]
    change target * (n + B * (n - pattern.length)) <
      den * (pattern.length + (B + 1) * (pattern.length + n))
    have left : target * (n + B * (n - pattern.length)) =
        target*n + B*(target*(n-pattern.length)) := by
      rw [Nat.mul_add, Nat.mul_left_comm target B]
    have right : den * (pattern.length + (B+1)*(pattern.length+n)) =
        den*pattern.length + B*(den*(pattern.length+n)) + den*(pattern.length+n) := by
      rw [Nat.add_mul B 1, Nat.one_mul, Nat.mul_add, Nat.mul_add,
        Nat.mul_left_comm den B, Nat.add_assoc]
    rw [left, right]
    have large : target * n < B := Nat.lt_succ_self _
    omega

private theorem polynomial_decreases {k d m p : Nat} (six : 6 ≤ k)
    (below : m ≤ p) (upper : p ≤ 2*d) :
    k * (m*d) + (p*p + p*d) ≤ k * (p*d) + (m*m + m*d) := by
  let gap := p-m
  have sum : p = m + gap := by dsimp [gap]; omega
  have mp : m*p = m*m + gap*m := calc
    m*p = m*(m+gap) := congrArg (m*·) sum
    _ = _ := by rw [Nat.mul_add, Nat.mul_comm m gap]
  have square : p*p = m*m + gap*(p+m) := calc
    p*p = (m+gap)*p := congrArg (·*p) sum
    _ = _ := by rw [Nat.add_mul, mp, Nat.mul_add]; omega
  have prod : p*d = m*d + gap*d := calc
    p*d = (m+gap)*d := congrArg (·*d) sum
    _ = _ := Nat.add_mul _ _ _
  have bound : p+m+d ≤ k*d := by
    have h := Nat.mul_le_mul_right d six
    omega
  have scaled := Nat.mul_le_mul_left gap bound
  rw [Nat.mul_add gap (p+m), ← Nat.mul_assoc gap k, Nat.mul_comm gap k,
    Nat.mul_assoc k gap] at scaled
  -- Expand only the occurrence under the factor k.
  have distributed : k*(p*d) = k*(m*d) + k*(gap*d) := by rw [prod, Nat.mul_add]
  omega

private theorem grid_improves {k den p : Nat} (six : 6 ≤ k)
    (upper : p ≤ 2*den)
    (margin : k*(p*den) + k*den < p*p + p*den + k*(den*den))
    {m : Nat} (below : m ≤ p) :
    (m+1)*(k*den) < (m+1+den)*m + den*(k*den) := by
  have mono := polynomial_decreases six below upper
  have hm : k*(m*den) + k*den < m*m + m*den + k*(den*den) := by omega
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul,
    Nat.mul_left_comm m k, Nat.mul_comm den m, Nat.mul_left_comm den k]
  omega

/-- For every rational target between one and the smaller root of the
paper's quadratic, realize a larger ratio. Conditions are expressed with
integer arithmetic: `num / den ≤ 2` and
`(num/den)^2 - (k-1)(num/den) + k > 0`. On `[1,2]` the quadratic
decreases strictly and its first zero is the claimed coefficient. -/
theorem sharp_lower {budget num den : Nat} (six : 6 ≤ budget) (denPos : 0 < den)
    (atLeastOne : den ≤ num) (atMostTwo : num ≤ 2*den)
    (below : budget*(num*den) < num*num + num*den + budget*(den*den))
    (M : Nat) :
    ∃ q ds, Space.Path (StepWithBudget budget) ([] : List (Event Nat)) ds q ∧
      M < size q ∧ num * size q < den * q.length := by
  let scale := budget*den + 1
  let D := den*scale
  let P := num*scale
  have dp : 0 < D := Nat.mul_pos denPos (by dsimp [scale]; omega)
  have low : D ≤ P := Nat.mul_le_mul_right scale atLeastOne
  have high : P ≤ 2 * D := by
    simpa only [P, D, Nat.mul_assoc] using Nat.mul_le_mul_right scale atMostTwo
  have margin : budget*(P*D) + budget*D < P*P + P*D + budget*(D*D) := by
    have big := Nat.mul_le_mul_right (scale*scale)
      (show budget*(num*den) + 1 ≤ num*num + num*den + budget*(den*den) by omega)
    have strict := Nat.mul_lt_mul_of_pos_right (show budget*den < scale by simp [scale])
      (show 0 < scale by simp [scale])
    have kt : budget*D < scale*scale := by simpa only [D, Nat.mul_assoc] using strict
    have scaled : budget*(P*D) + scale*scale ≤ P*P + P*D + budget*(D*D) := by
      simp only [P, D, Nat.add_mul, Nat.one_mul] at big ⊢
      have e₁ : budget * (num * scale * (den * scale)) = budget * (num * den) * (scale*scale) := by ac_rfl
      have e₂ : num * scale * (num * scale) = num*num*(scale*scale) := by ac_rfl
      have e₃ : num * scale * (den * scale) = num*den*(scale*scale) := by ac_rfl
      have e₄ : budget * (den * scale * (den * scale)) = budget*(den*den)*(scale*scale) := by ac_rfl
      rwa [e₁, e₂, e₃, e₄]
    omega
  have attain : ∀ m ≤ P+1, ∃ pattern, Repeatable budget pattern ∧
      0 < pattern.count true ∧ m * pattern.count true ≤ D * pattern.length := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨[true], repeatable_singleton budget, by decide, by simp⟩
    | succ m ih =>
      intro upper
      obtain ⟨p, hp, alive, current⟩ := ih (by omega)
      by_cases hit : (m+1)*p.count true ≤ D*p.length
      · exact ⟨p, hp, alive, hit⟩
      · have limit : m+1 ≤ budget*D := by
          have h := Nat.mul_le_mul_right D six
          omega
        have comp := Nat.mul_le_mul_right (p.count true) limit
        have fit : p.length ≤ budget*p.count true := by
          apply Nat.le_of_mul_le_mul_left _ dp
          rw [← Nat.mul_assoc, Nat.mul_comm D budget]
          omega
        have improves := cross_limit current alive fit
          (grid_improves six high margin (show m ≤ P by omega))
        obtain ⟨next, _, ready, pop, reach, _, _⟩ :=
          realize_next hp alive (by omega) fit improves
        exact ⟨next, ready, pop, Nat.le_of_lt reach⟩
  obtain ⟨p, ready, pop, reach⟩ := attain (P+1) (by omega)
  have ratio : num*p.count true < den*p.length := by
    have compared : P*p.count true < D*p.length := by
      rw [Nat.add_mul, Nat.one_mul] at reach
      omega
    have scaled : (num*p.count true)*scale < (den*p.length)*scale := by
      simpa only [P, D, Nat.mul_right_comm num scale, Nat.mul_right_comm den scale] using compared
    exact Nat.lt_of_mul_lt_mul_right scaled
  let repetitions := M+1
  obtain ⟨q, ds, run, shape⟩ := concrete_history (ready repetitions)
  have len : q.length = repetitions*p.length := by rw [← mask_length q, shape, length_copies]
  have count : size q = repetitions*p.count true := by rw [← mask_live q, shape, live_copies]
  refine ⟨q, ds, run, ?_, ?_⟩
  · rw [count]
    have lower := Nat.mul_le_mul_left repetitions (show 1 ≤ p.count true by omega)
    rw [Nat.mul_one] at lower
    have greater : M < repetitions := Nat.lt_succ_self _
    omega
  · rw [count, len, Nat.mul_left_comm num repetitions, Nat.mul_left_comm den repetitions]
    exact Nat.mul_lt_mul_of_pos_left ratio (Nat.succ_pos _)

/-- The ratios of the ideal passes, recorded as numerator and denominator.
The next pair represents the map (r \mapsto (k+r)/(k-r)). -/
inductive IdealPass (budget : Nat) : Nat → Nat → Prop where
  | start : IdealPass budget 1 1
  | next {w a} (prior : IdealPass budget w a) (allowed : w < budget*a) :
      IdealPass budget (w+budget*a) (budget*a-w)

private theorem compare_next {s p w v : Nat} (first : s ≤ p) (second : w ≤ v)
    (ordered : v*s ≤ p*w) :
    (s+p)*(v-w) ≤ (w+v)*(p-s) := by
  have left := congrArg ((s+p)*·) (Nat.sub_add_cancel second)
  have right := congrArg ((w+v)*·) (Nat.sub_add_cancel first)
  change (s+p)*(v-w+w) = (s+p)*v at left
  change (w+v)*(p-s+s) = (w+v)*p at right
  rw [Nat.mul_add, Nat.add_mul s p w, Nat.add_mul s p v,
    Nat.mul_comm s w, Nat.mul_comm p w, Nat.mul_comm s v, Nat.mul_comm p v] at left
  rw [Nat.mul_add, Nat.add_mul w v s, Nat.add_mul w v p] at right
  have commute : v*p = p*v := Nat.mul_comm _ _
  rw [commute] at right
  rw [Nat.mul_comm p w] at ordered
  omega

private theorem finite_pass_below {s p w v B : Nat} (first : s ≤ p) (second : w ≤ v)
    (ordered : v*s ≤ p*w) :
    (v-w)*(s+(B+1)*(s+p)) ≤ (w+v)*(p+B*(p-s)) := by
  let d := v-w
  let t := w+v
  have base : (s+p)*d ≤ t*(p-s) := compare_next first second ordered
  have marked := Nat.mul_le_mul_right s (show d ≤ t by dsimp [d,t]; omega)
  have scaled := Nat.mul_le_mul_left B base
  have put : d*((B+1)*(s+p)) = B*((s+p)*d) + (s+p)*d := by
    rw [Nat.mul_left_comm d, Nat.add_mul, Nat.one_mul, Nat.mul_comm d (s+p)]
  have take : t*(p+B*(p-s)) = t*p+B*(t*(p-s)) := by
    rw [Nat.mul_add, Nat.mul_left_comm t B]
  have both := congrArg (t*·) (Nat.sub_add_cancel first)
  change t*(p-s+s) = t*p at both
  rw [Nat.mul_add] at both
  change d*(s+(B+1)*(s+p)) ≤ t*(p+B*(p-s))
  rw [Nat.mul_add, put, take]
  omega

private theorem ideal_positive {k w a : Nat} (h : IdealPass k w a) :
    0 < w ∧ 0 < a := by
  induction h with
  | start => decide
  | next _ allowed ih => omega

private theorem approximate_previous {k w a num den : Nat} (width : 0 < w)
    (allowed : w < k*a)
    (target : num*(k*a-w) < den*(w+k*a)) :
    ∃ p q, p*a < q*w ∧
      num*(k*q) < (num+den)*p+den*(k*q) := by
  let v := k*a
  let scale := num+den+1
  let p := w*scale-1
  let q := a*scale
  have positive : 0 < w*scale := Nat.mul_pos width (by dsimp [scale]; omega)
  have wp : p+1 = w*scale := by dsimp [p]; omega
  have scaledWidth := congrArg (·*a) wp
  change (p+1)*a = (w*scale)*a at scaledWidth
  rw [Nat.add_mul, Nat.one_mul] at scaledWidth
  have same : (w*scale)*a = q*w := by dsimp [q]; ac_rfl
  have va : 0 < a := by
    by_cases zero : a = 0
    · simp [zero] at allowed
    · omega
  refine ⟨p, q, by omega, ?_⟩
  change num*(v-w) < den*(w+v) at target
  have eq := congrArg (num*·) (Nat.sub_add_cancel (show w ≤ v from Nat.le_of_lt allowed))
  change num*(v-w+w) = num*v at eq
  rw [Nat.mul_add] at eq
  rw [Nat.mul_add] at target
  have limit : num*v+1 ≤ (num+den)*w+den*v := by rw [Nat.add_mul]; omega
  have scaled := Nat.mul_le_mul_right scale limit
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc (num+den) w scale] at scaled
  have adjust := congrArg ((num+den)*·) wp
  change (num+den)*(p+1) = (num+den)*(w*scale) at adjust
  rw [Nat.mul_add, Nat.mul_one] at adjust
  have expand : k*q = v*scale := by simp [q,v,Nat.mul_assoc]
  rw [expand, ← Nat.mul_assoc num v, ← Nat.mul_assoc den v]
  change num*v*scale < (num+den)*p+den*v*scale
  dsimp only [scale] at scaled adjust ⊢
  omega

private theorem approximate_passes {k w a : Nat} (pass : IdealPass k w a) :
    ∀ num den, num*a < den*w →
    ∃ pattern, Repeatable k pattern ∧ 0 < pattern.count true ∧
      num*pattern.count true < den*pattern.length ∧
      a*pattern.length ≤ w*pattern.count true := by
  induction pass with
  | start =>
    intro num den near
    exact ⟨[true], repeatable_singleton k, by decide, by simpa using near, by decide⟩
  | @next w a prior allowed ih =>
    intro num den near
    have ⟨width, population⟩ := ideal_positive prior
    obtain ⟨p, q, prev, improves⟩ := approximate_previous width allowed near
    obtain ⟨pattern, ready, pop, reaches, upper⟩ := ih p q prev
    have kpos : 0 < k := by
      by_cases zero : k = 0
      · simp [zero] at allowed
      · omega
    have growth := Nat.mul_le_mul_right (pattern.count true) (Nat.le_of_lt allowed)
    have fit : pattern.length ≤ k*pattern.count true := by
      apply Nat.le_of_mul_le_mul_left _ population
      rw [Nat.mul_left_comm a k, ← Nat.mul_assoc k a]
      omega
    have strict := cross_limit (Nat.le_of_lt reaches) pop fit improves
    obtain ⟨next, B, repeatable, liveNext, reachesNext, len, live⟩ :=
      realize_next ready pop kpos fit strict
    refine ⟨next, repeatable, liveNext, reachesNext, ?_⟩
    rw [len, live]
    have scaled := Nat.mul_le_mul_left k upper
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm k w] at scaled
    exact finite_pass_below fit (Nat.le_of_lt allowed) scaled

/-- The repeated-pass lemma with both inequalities cleared of denominators.
Every target strictly below an ideal iterate is exceeded by some legal
history with that iterate as an upper bound and arbitrarily large size. -/
theorem queue_passes {k w a num den : Nat} (passes : IdealPass k w a)
    (target : num*a < den*w) (M : Nat) :
    ∃ q ds, Space.Path (StepWithBudget k) ([] : List (Event Nat)) ds q ∧
      M < size q ∧ num * size q < den * q.length ∧ a * q.length ≤ w * size q := by
  obtain ⟨p, ready, pop, lower, upper⟩ := approximate_passes passes num den target
  obtain ⟨q, ds, run, maskEq⟩ := concrete_history (ready (M+1))
  have count : size q = (M+1)*p.count true := by rw [← mask_live q, maskEq, live_copies]
  have length : q.length = (M+1)*p.length := by rw [← mask_length q, maskEq, length_copies]
  refine ⟨q, ds, run, ?_, ?_, ?_⟩
  · rw [count]
    have more := Nat.mul_le_mul_left (M+1) (show 1 ≤ p.count true by omega)
    rw [Nat.mul_one] at more
    omega
  · rw [length, count, Nat.mul_left_comm num, Nat.mul_left_comm den]
    exact Nat.mul_lt_mul_of_pos_left lower (Nat.succ_pos _)
  · rw [length, count, Nat.mul_left_comm a, Nat.mul_left_comm w]
    exact Nat.mul_le_mul_left _ upper

/-- Squared comparison with the paper's sharp coefficient
`(k - 1 - √((k - 3)² - 8)) / 2`. The first inequality selects the
smaller-root branch before squaring. This comparison is exact for positive
denominators and uses no real-number library. -/
def BelowSharpCoefficient (k num den : Nat) : Prop :=
  2*num < (k-1)*den ∧ ((k-3)^2-8)*den^2 < ((k-1)*den - 2*num)^2

private theorem discriminant_identity {k : Nat} (six : 6 ≤ k) :
    (k-1)^2 = (k-3)^2-8 + 4*k := by
  let a := k - 3
  have large : 3 ≤ a := by dsimp [a]; omega
  have two : k - 1 = a + 2 := by dsimp [a]; omega
  have kEq : k = a+3 := by dsimp [a]; omega
  change (k-1)^2 = a^2-8 + 4*k
  rw [two, kEq]
  have square := Nat.mul_le_mul large large
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm a 2] at *
  omega

private theorem square_difference {x y : Nat} (xy : y ≤ x) :
    (x-y)^2 + 2*(x*y) = x^2 + y^2 := by
  let d := x-y
  have eq : d+y = x := Nat.sub_add_cancel xy
  change d^2 + 2*(x*y) = x^2 + y^2
  rw [← eq]
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm d y]
  omega

private theorem radical_iff_quadratic {k num den : Nat} (six : 6 ≤ k)
    (branch : 2*num ≤ (k-1)*den) :
    (((k-3)^2-8)*den^2 < ((k-1)*den - 2*num)^2) ↔
      k*(num*den) < num*num + num*den + k*(den*den) := by
  let disc := ((k-3)^2-8)*den^2
  let scaled := (k-1)*den
  let gap := scaled-2*num
  have scaledSq : scaled^2 = disc + 4*(k*(den*den)) := by
    change ((k-1)*den)^2 = _
    rw [Nat.mul_pow, discriminant_identity six, Nat.add_mul]
    change disc + (4*k)*den^2 = _
    rw [Nat.pow_two, Nat.mul_assoc]
  have gapSq := square_difference branch
  change gap^2 + 2*(scaled*(2*num)) = scaled^2 + (2*num)^2 at gapSq
  have twoSq : (2*num)^2 = 4*(num*num) := by
    rw [Nat.pow_two]
    change (2*num)*(2*num) = (2*2)*(num*num)
    ac_rfl
  have factor : 2*(scaled*(2*num)) = 4*((k-1)*(num*den)) := by
    change 2*(((k-1)*den)*(2*num)) = (2*2)*((k-1)*(num*den))
    ac_rfl
  have decrement : k*(num*den) = (k-1)*(num*den) + num*den := by
    calc
      _ = ((k-1)+1)*(num*den) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  rw [scaledSq, twoSq, factor] at gapSq
  change (disc < gap^2) ↔ _
  omega

private theorem quadratic_at_two {k den : Nat} (six : 6 ≤ k) :
    (2*den)*(2*den) + (2*den)*den + k*(den*den) ≤ k*((2*den)*den) := by
  have bound := Nat.mul_le_mul_right (den*den) six
  have a : (2*den)*(2*den) = 4*(den*den) := by
    change (2*den)*(2*den) = (2*2)*(den*den)
    ac_rfl
  have b : (2*den)*den = 2*(den*den) := Nat.mul_assoc ..
  rw [a, b, Nat.mul_left_comm k 2]
  omega

private theorem in_lower_branch {k num den : Nat} (six : 6 ≤ k)
    (denPos : 0 < den) (atMostTwo : num ≤ 2*den) :
    2*num < (k-1)*den := by
  have h := Nat.mul_le_mul_right den (show 5 ≤ k-1 by omega)
  omega

/-- The square-root comparison and the polynomial tests used by the FIFO
induction and witness construction specify the very same cut. -/
theorem belowSharpCoefficient_iff {k num den : Nat} (six : 6 ≤ k)
    (denPos : 0 < den) :
    BelowSharpCoefficient k num den ↔
      num ≤ 2*den ∧ k*(num*den) < num*num + num*den + k*(den*den) := by
  constructor
  · rintro ⟨branch, square⟩
    have bb := in_lower_branch six denPos (Nat.le_refl (2*den))
    have f := radical_iff_quadratic (num := 2*den) six (Nat.le_of_lt bb)
    have atTwo : ((k-1)*den - 2*(2*den))^2 ≤ ((k-3)^2-8)*den^2 :=
      Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (quadratic_at_two six) (f.mp h))
    have limit : num ≤ 2*den := by
      by_cases bounded : num ≤ 2*den
      · exact bounded
      · have gaps : (k-1)*den - 2*num ≤ (k-1)*den - 2*(2*den) := by omega
        exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_left gaps 2) atTwo)) square)
    exact ⟨limit, (radical_iff_quadratic six (Nat.le_of_lt branch)).mp square⟩
  · rintro ⟨limit, quad⟩
    have branch := in_lower_branch six denPos limit
    exact ⟨branch, (radical_iff_quadratic six (Nat.le_of_lt branch)).mpr quad⟩
private theorem belowSharpCoefficient_of_lt_one {k num den : Nat} (six : 6 ≤ k)
    (denPos : 0 < den) (below : num < den) : BelowSharpCoefficient k num den := by
  have scaled := Nat.mul_lt_mul_of_pos_right below denPos
  have compared := Nat.mul_lt_mul_of_pos_left scaled (show 0 < k by omega)
  apply (belowSharpCoefficient_iff six denPos).mpr
  omega

/-- Every legal fixed-budget history obeys every rational bound on or
above the sharp coefficient. This direction holds in any key universe. -/
theorem sharp_upper {α : Type} [DecidableEq α] {k num den : Nat} {q : List (Event α)}
    (six : 6 ≤ k) (denPos : 0 < den) (above : ¬ BelowSharpCoefficient k num den)
    {edits : List Bool} (history : Space.Path (StepWithBudget k) [] edits q) :
    den * q.length ≤ num * size q := by
  by_cases within : num ≤ 2*den
  · have geOne : den ≤ num := Nat.le_of_not_gt (fun h =>
      above (belowSharpCoefficient_of_lt_one six denPos h))
    have quad := Nat.le_of_not_gt (fun h =>
      above ((belowSharpCoefficient_iff six denPos).mpr ⟨within, h⟩))
    exact queue_length_of_quadratic history den num geOne quad
  · have two : q.length ≤ 2 * size q :=
      by simpa using queue_length_of_budget history 1 1 (by simpa using six)
    exact Nat.le_trans (Nat.mul_le_mul_left den two) (by
      rw [← Nat.mul_assoc, Nat.mul_comm den 2]
      exact Nat.mul_le_mul_right _ (by omega))

private theorem sharp_coefficient_witness {k num den : Nat} (six : 6 ≤ k)
    (denPos : 0 < den) (below : BelowSharpCoefficient k num den) (M : Nat) :
    ∃ q ds, Space.Path (StepWithBudget k) ([] : List (Event Nat)) ds q ∧
      M < size q ∧ num * size q < den * q.length := by
  by_cases geOne : den ≤ num
  · obtain ⟨within, quad⟩ := (belowSharpCoefficient_iff six denPos).mp below
    exact sharp_lower six denPos geOne within quad M
  · obtain ⟨q, ds, reachable, shape⟩ :=
      concrete_history (repeatable_singleton k (M+1))
    have length : q.length = M + 1 := by
      rw [← mask_length q, shape, length_copies]
      simp
    have count : size q = M + 1 := by
      rw [← mask_live q, shape, live_copies]
      simp
    refine ⟨q, ds, reachable, by omega, ?_⟩
    rw [count, length]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos M)

/-- The paper's sharp-cleanup-threshold theorem. For budgets one through
five the singleton has unbounded queue length. For higher budgets the
rational bounds on all legal histories and the attainable strict lower
bounds, even at arbitrarily large population, meet at the exact squared
comparison to the paper's square-root coefficient. -/
theorem sharp_cleanup_threshold (k : Nat) :
    (1 ≤ k → k ≤ 5 → ∀ M, ∃ q ds,
      Space.Path (StepWithBudget k) ([] : List (Event Nat)) ds q ∧
      size q = 1 ∧ M < q.length) ∧
    (6 ≤ k → ∀ num den, 0 < den →
      ((∀ q ds, Space.Path (StepWithBudget k) ([] : List (Event Nat)) ds q →
        den * q.length ≤ num * size q) ↔ ¬ BelowSharpCoefficient k num den) ∧
      ((∀ M, ∃ q ds, Space.Path (StepWithBudget k) ([] : List (Event Nat)) ds q ∧
        M < size q ∧ num * size q < den * q.length) ↔ BelowSharpCoefficient k num den)) := by
  refine ⟨singleton_unbounded, fun six num den denPos => ⟨?_, ?_⟩⟩
  · constructor
    · intro closed below
      obtain ⟨q, ds, hist, _, tooLarge⟩ := sharp_coefficient_witness six denPos below 0
      exact Nat.not_lt_of_ge (closed q ds hist) tooLarge
    · intro above q ds hist
      exact sharp_upper six denPos above hist
  · constructor
    · intro unbounded
      by_cases below : BelowSharpCoefficient k num den
      · exact below
      · obtain ⟨q, ds, hist, _, tooLarge⟩ := unbounded 0
        exact False.elim (Nat.not_lt_of_ge (sharp_upper six denPos below hist) tooLarge)
    · exact sharp_coefficient_witness six denPos

end QuHash.Passes
