import QuHash.SpaceBridge

namespace QuHash.Bridge

variable {α : Type}

/-- Remaining end-of-round appearances of already obsolete entries,
assuming six inspections per round. Ranks are zero-based. -/
def rankDebt : List (Option α) → Nat → Nat
  | [], _ => 0
  | tag :: ts, rank => (if tag.isNone then rank / 6 else 0) + rankDebt ts (rank + 1)

private theorem rankDebt_append (xs ys : List (Option α)) (i : Nat) :
    rankDebt (xs ++ ys) i = rankDebt xs i + rankDebt ys (i + xs.length) := by
  induction xs generalizing i with
  | nil => simp [rankDebt]
  | cons x xs ih =>
    simp only [List.cons_append, rankDebt, ih, List.length_cons]
    rw [show i + 1 + xs.length = i + (xs.length + 1) by omega, Nat.add_assoc]

/-- A sweep preserves the number of live keys selected by any owner test. -/
private theorem filteredCleanSize (owner : α → Bool) (k : Nat) (marks : List (Option α)) :
    (((cleanMany k marks).filterMap id).filter owner).length =
      ((marks.filterMap id).filter owner).length := by
  induction k generalizing marks with
  | zero => rfl
  | succ k ih =>
    rw [cleanMany, ih]
    cases marks with
    | nil => rfl
    | cons tag rest =>
      cases tag with
      | none => rfl
      | some x =>
        cases own : owner x <;>
          simp [cleanTags, List.filterMap_append, own] <;> omega

private theorem live_rankDebt (q : List (Option α)) (i : Nat)
    (alive : ∀ x ∈ q, Option.isSome x = true) : rankDebt q i = 0 := by
  induction q generalizing i with
  | nil => rfl
  | cons x q ih =>
    have ht := alive x (by simp)
    have hs := ih (i + 1) (by intro y h; exact alive y (by simp [h]))
    cases x <;> simp_all [rankDebt]

private theorem prefix_rankDebt (q : List (Option α)) (i : Nat)
    (short : i + q.length ≤ 6) : rankDebt q i = 0 := by
  induction q generalizing i with
  | nil => rfl
  | cons x q ih =>
    have zero : i / 6 = 0 := by simp at short; omega
    have tail := ih (i+1) (by simp at short; omega)
    cases x <;> simp [rankDebt, zero, tail]

variable [DecidableEq α]

private theorem rankDebt_shift (q : List (Option α)) (i : Nat) :
    rankDebt q (i + 6) = rankDebt q i + q.count none := by
  induction q generalizing i with
  | nil => simp [rankDebt]
  | cons x q ih =>
    have eq : i + 6 + 1 = i + 1 + 6 := by omega
    have div : (i + 6) / 6 = i / 6 + 1 := by omega
    cases x <;> simp [rankDebt, eq, ih, div] <;> omega

/-- Cleanup spends one unit of rank debt for each obsolete entry left
in the queue at the end of the sweep. -/
theorem rankDebt_clean (q : List (Option α)) (length : 6 ≤ q.length) :
    rankDebt (cleanMany 6 q) 0 + (cleanMany 6 q).count none = rankDebt q 0 := by
  let xs := q.take 6
  let ys := q.drop 6
  have split : xs ++ ys = q := List.take_append_drop _ _
  have len : xs.length = 6 := by simp [xs, Nat.min_eq_left length]
  have clean : cleanMany 6 q = ys ++ xs.filter Option.isSome := by
    rw [← len, ← split]
    exact cleanMany_prefix xs ys
  have tagsLive : ∀ x ∈ xs.filter Option.isSome, Option.isSome x = true := by
    intro x mem
    exact (List.mem_filter.mp mem).2
  have filtered : (xs.filter Option.isSome).count none = 0 := by
    apply List.count_eq_zero.mpr
    intro present
    have h := tagsLive none present
    simp at h
  rw [clean, List.count_append, filtered, Nat.add_zero, rankDebt_append,
    live_rankDebt _ _ tagsLive, Nat.add_zero, ← split, rankDebt_append,
    prefix_rankDebt xs 0 (by simp [len]), Nat.zero_add, Nat.zero_add, len]
  exact (rankDebt_shift ys 0).symm

private theorem delete_tags {q : List (Event α)} {x : α} {left right : List (Option α)}
    (atRank : tags q = left ++ some x :: right) :
    tags (q ++ [⟨x, false⟩]) = (left ++ none :: right) ++ [none] := by
  have count := one_tag q x
  rw [atRank, List.count_append] at count
  simp at count
  have leftAbsent : some x ∉ left := List.count_eq_zero.mp (by omega)
  have rightAbsent : some x ∉ right := List.count_eq_zero.mp (by omega)
  rw [tags_append, atRank, List.map_append, List.map_cons, clear_absent _ _ leftAbsent,
    clear_absent _ _ rightAbsent]
  simp [fresh, clear]

/-- Expands the two rank charges in the paper when an existing live tag
at zero-based rank `left.length` is deleted. -/
theorem rankDebt_delete {q : List (Event α)} {x : α} {left right : List (Option α)}
    (atRank : tags q = left ++ some x :: right) :
    rankDebt (tags (q ++ [⟨x, false⟩])) 0 =
      rankDebt (tags q) 0 + left.length / 6 + q.length / 6 := by
  have len : (left ++ some x :: right).length = q.length := by
    rw [← atRank, tags_length]
  rw [delete_tags atRank, atRank, rankDebt_append, rankDebt_append, rankDebt_append]
  simp [rankDebt] at len ⊢
  omega

/-- The concrete one-round accounting in the average-load proof. An
insertion of a fresh replacement adds zero debt and leaves the number
of obsolete entries unchanged. -/
theorem average_round {q : List (Event α)} {x y : α}
    {left right : List (Option α)} (validQueue : valid q)
    (atRank : tags q = left ++ some x :: right)
    (freshKey : live (update q ⟨x, false⟩) y = false)
    (length : 6 ≤ q.length) :
    let next := update (update q ⟨x, false⟩) ⟨y, true⟩
    rankDebt (tags next) 0 + (tags next).count none =
      rankDebt (tags q) 0 + left.length / 6 + q.length / 6 := by
  let afterDelete := update q ⟨x, false⟩
  have liveKey : live q x = true := (mem_keys_iff q x).mp
    ((mem_keys_tag q x).mpr (by simp [atRank]))
  have legalDelete : legal q ⟨x, false⟩ := liveKey
  have appendedValid := append_valid validQueue legalDelete
  have appendedLength : 6 ≤ q.length + 1 := by omega
  have swept : tags afterDelete = cleanMany 6 (tags (q ++ [⟨x, false⟩])) := by
    dsimp [afterDelete]
    simpa [update, Nat.min_eq_left appendedLength] using tags_sweep 6 appendedValid
  have absent : some y ∉ tags afterDelete := by
    intro present
    have active := (mem_keys_iff afterDelete y).mp ((mem_keys_tag afterDelete y).mpr present)
    simp [afterDelete, freshKey] at active
  have appendLive : tags (update afterDelete ⟨y, true⟩) = tags afterDelete ++ [some y] := by
    simp [update, tags_append, clear_absent _ _ absent, fresh]
  change rankDebt (tags (update afterDelete ⟨y, true⟩)) 0 +
      (tags (update afterDelete ⟨y, true⟩)).count none = _
  rw [appendLive, rankDebt_append, List.count_append]
  simp [rankDebt]
  simp only [swept]
  rw [rankDebt_clean _ (by simpa using appendedLength), rankDebt_delete atRank]

/-- Deleting and inserting an absent replacement preserves the number of
live keys. -/
theorem replacement_size {q : List (Event α)} {x y : α} {left right : List (Option α)}
    (validQueue : valid q) (atRank : tags q = left ++ some x :: right)
    (freshKey : live (update q ⟨x, false⟩) y = false) :
    size (update (update q ⟨x, false⟩) ⟨y, true⟩) = size q := by
  let afterDelete := update q ⟨x, false⟩
  have legalDelete : legal q ⟨x, false⟩ := (mem_keys_iff q x).mp
    ((mem_keys_tag q x).mpr (by simp [atRank]))
  have swept : size afterDelete = size (q ++ [⟨x, false⟩]) := by
    unfold size keys
    dsimp [afterDelete]
    simp only [update, updateWithBudget, Bool.false_eq_true, if_false]
    rw [tags_sweep _ (append_valid validQueue legalDelete), clean_size]
  have absent : some y ∉ tags afterDelete := by
    intro present
    have active := (mem_keys_iff afterDelete y).mp ((mem_keys_tag afterDelete y).mpr present)
    simp [afterDelete, freshKey] at active
  have appendLive : tags (update afterDelete ⟨y, true⟩) = tags afterDelete ++ [some y] := by
    simp [update, tags_append, clear_absent _ _ absent, fresh]
  have grow : size (update afterDelete ⟨y, true⟩) = size afterDelete + 1 := by
    simp [size, keys, appendLive, List.filterMap_append]
  rw [grow, swept]
  simp [size, keys, delete_tags atRank, atRank, List.filterMap_append]
  omega

/-- A queue of live pluses alone has no carried occupancy debt. -/
theorem rankDebt_initial {q : List (Event α)} (onlyLive : q.length = size q) :
    rankDebt (tags q) 0 = 0 := by
  have partition := entries_partition (tags q)
  change (tags q).length = size q + (tags q).count none at partition
  rw [tags_length, onlyLive] at partition
  have clean : none ∉ tags q := List.count_eq_zero.mp (by omega)
  apply live_rankDebt
  intro x member
  cases x with
  | none => exact False.elim (clean member)
  | some x => rfl

end QuHash.Bridge

namespace QuHash.Average

/-- The sum of a natural-valued observable on a finite sample. Repeated
observations represent multiplicity in a uniform sample. -/
def total (f : T → Nat) (xs : List T) : Nat := (xs.map f).sum

private theorem total_le (xs : List T) (a b : T → Nat)
    (bound : ∀ x ∈ xs, a x ≤ b x) : total a xs ≤ total b xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := bound x (by simp)
    have ht := ih (by intro y hy; exact bound y (by simp [hy]))
    exact Nat.add_le_add hx ht

private theorem total_add (xs : List T) (a b : T → Nat) :
    total (fun x => a x + b x) xs = total a xs + total b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

private theorem total_mul (xs : List T) (f : T → Nat) (k : Nat) :
    total (fun x => k * f x) xs = k * total f xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at *
    rw [ih]

private theorem rank_sum_sorted (L : Nat) (ranks : List Nat)
    (sorted : ranks.Pairwise (· > ·))
    (bounded : ∀ x ∈ ranks, x < L) :
    2 * ranks.sum + ranks.length * ranks.length ≤ 2 * (L * ranks.length) := by
  induction ranks generalizing L with
  | nil => simp
  | cons x xs ih =>
    have hx := bounded x (by simp)
    have tail := (List.pairwise_cons.mp sorted).2
    have lower := ih x tail (List.pairwise_cons.mp sorted).1
    have moved := Nat.mul_le_mul_right xs.length (show x + 1 ≤ L by omega)
    simp only [List.length_cons, List.sum_cons, Nat.mul_add, Nat.add_mul,
      Nat.mul_one, Nat.one_mul] at moved ⊢
    omega

private theorem strictlyDescending {ranks : List Nat}
    (sorted : ranks.Pairwise (fun a b => decide (b ≤ a) = true)) (distinct : ranks.Nodup) :
    ranks.Pairwise (· > ·) := by
  induction ranks with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨below, tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨absent, distinctTail⟩ := List.nodup_cons.mp distinct
    refine List.pairwise_cons.mpr ⟨?_, ih tail distinctTail⟩
    intro y mem
    have h := of_decide_eq_true (below y mem)
    exact Nat.lt_of_le_of_ne h (fun eq => absent (eq ▸ mem))

private theorem perm_sum {xs ys : List Nat} (perm : xs.Perm ys) : xs.sum = ys.sum := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y xs => simp [Nat.add_comm, Nat.add_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Uniform deletion bounds the summed rank of distinct eligible pluses.
The conclusion clears the uniform choice's denominator. -/
theorem honest_rank_sum (L : Nat) (ranks : List Nat) (distinct : ranks.Nodup)
    (bounded : ∀ x ∈ ranks, x < L) :
    2 * ranks.sum + ranks.length * ranks.length ≤ 2 * (L * ranks.length) := by
  let order : Nat → Nat → Bool := fun a b => decide (b ≤ a)
  let sorted := ranks.mergeSort order
  have perm : sorted.Perm ranks := List.mergeSort_perm _ _
  have descending : sorted.Pairwise (· > ·) := by
    have sortedLE : sorted.Pairwise (fun a b => order a b = true) :=
      List.sorted_mergeSort
        (fun a b c ab bc => by simp [order] at *; omega)
        (fun a b => by simp [order]; omega) _
    have noTie : sorted.Nodup := perm.nodup_iff.mpr distinct
    exact strictlyDescending sortedLE noTie
  have rankTotal := perm_sum perm
  have bound := rank_sum_sorted L sorted descending
    (by intro x mem; exact bounded x (perm.mem_iff.mp mem))
  simpa only [rankTotal, perm.length_eq] using bound

/-- A single observation in a sample of rounds. -/
structure Observation where
  before : Nat
  rank : Nat
  honest : Bool

def Observation.honestCount (o : Observation) : Nat := if o.honest then 1 else 0

/-- A conditional group at one history. An honest group's (H) possible
targets each occur once. Repeating a group represents additional mass.
An adversarial group records one arbitrarily chosen legal rank. -/
inductive UniformGroup (H : Nat) where
  | honest (before : Nat) (ranks : List Nat) (population : ranks.length = H)
      (distinct : ranks.Nodup) (legal : ∀ rank ∈ ranks, rank < before)
  | adversarial (before rank : Nat) (legal : rank < before)

def UniformGroup.observations {H : Nat} : UniformGroup H → List Observation
  | .honest before ranks _ _ _ => ranks.map fun rank => ⟨before, rank, true⟩
  | .adversarial before rank _ => [⟨before, rank, false⟩]

private theorem const_total (xs : List T) (n : Nat) :
    total (fun _ => n) xs = xs.length * n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

private theorem group_saving {H : Nat} (g : UniformGroup H) :
    2 * total Observation.rank g.observations +
      total Observation.honestCount g.observations * H ≤
      2 * total Observation.before g.observations := by
  cases g with
  | adversarial before rank legal =>
    simp [UniformGroup.observations, Observation.honestCount, total]
    omega
  | honest before ranks population distinct legal =>
    have counts : total Observation.honestCount
        (ranks.map fun rank => (⟨before, rank, true⟩ : Observation)) = ranks.length := by
      simp only [total, List.map_map, Function.comp_def, Observation.honestCount,
        if_true]
      simpa [total] using const_total ranks 1
    have lengths : total Observation.before
        (ranks.map fun rank => (⟨before, rank, true⟩ : Observation)) = ranks.length * before := by
      simpa only [total, List.map_map, Function.comp_def] using const_total ranks before
    have bound := honest_rank_sum before ranks distinct legal
    rw [UniformGroup.observations, counts, lengths, ← population,
      Nat.mul_comm ranks.length before]
    simpa [total, List.map_map, Function.comp_def] using bound

private theorem total_append (xs ys : List T) (f : T → Nat) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.cons_append, List.map_cons, List.sum_cons] at *
    omega

private theorem flat_total (xs : List T) (g : T → List U) (f : U → Nat) :
    total f (xs.flatMap g) = total (fun x => total f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, total_append, ih]
    rfl

private theorem groups_saving {H : Nat} (groups : List (UniformGroup H)) :
    let obs := groups.flatMap UniformGroup.observations
    2 * total Observation.rank obs + total Observation.honestCount obs * H ≤
      2 * total Observation.before obs := by
  induction groups with
  | nil => simp [total]
  | cons group rest ih =>
    simp only [List.flatMap_cons, total_append, Nat.add_mul]
    have first := group_saving group
    omega

/-- A round records queue lengths, debt, and the zero-based rank of the
spent plus. `rankDebt_delete` and `average_round` justify `account`
for concrete FIFO rounds. -/
structure Round (n : Nat) where
  before : Nat
  after : Nat
  debtBefore : Nat
  debtAfter : Nat
  rank : Nat
  honest : Bool
  fixedSize : n ≤ after
  rankBound : rank < before
  account : debtAfter + (after - n) = debtBefore + rank / 6 + before / 6

/-- Build one accounted round from the actual queue operations. -/
def Round.ofQueue {α : Type} [DecidableEq α] {q : List (Event α)} {x y : α}
    {left right : List (Option α)} (honest : Bool)
    (validQueue : valid q) (atRank : Bridge.tags q = left ++ some x :: right)
    (freshKey : live (update q ⟨x, false⟩) y = false)
    (length : 6 ≤ q.length) : Round (Bridge.size q) :=
  let next := update (update q ⟨x, false⟩) ⟨y, true⟩
  let card := Bridge.replacement_size validQueue atRank freshKey
  let count := Bridge.entries_partition (Bridge.tags next)
  have partition : next.length = Bridge.size q + (Bridge.tags next).count none := by
    change (Bridge.tags next).length = Bridge.size next + _ at count
    rwa [Bridge.tags_length, card] at count
  { before := q.length
    after := next.length
    debtBefore := Bridge.rankDebt (Bridge.tags q) 0
    debtAfter := Bridge.rankDebt (Bridge.tags next) 0
    rank := left.length
    honest := honest
    fixedSize := by omega
    rankBound := by
      have h := congrArg List.length atRank
      simp at h
      omega
    account := by
      have h := Bridge.average_round validQueue atRank freshKey length
      change Bridge.rankDebt (Bridge.tags next) 0 + (Bridge.tags next).count none = _ at h
      rw [show next.length - Bridge.size q = (Bridge.tags next).count none by omega]
      exact h }

/-- A chronological trace with exact state accounting across rounds. -/
inductive Trace (n : Nat) : Nat → Nat → List (Round n) → Prop where
  | nil (length debt : Nat) : Trace n length debt []
  | cons (r : Round n) {rs} (rest : Trace n r.after r.debtAfter rs) :
      Trace n r.before r.debtBefore (r :: rs)

private theorem trace_charge {n L debt} {rs : List (Round n)} (trace : Trace n L debt rs) :
    6 * total (fun r => r.after - n) rs ≤
      6 * debt + total Round.rank rs + total Round.before rs := by
  induction trace with
  | nil => simp [total]
  | cons r rest ih =>
    have hr := r.account
    have qr : r.rank / 6 * 6 ≤ r.rank := Nat.div_mul_le_self _ _
    have ql : r.before / 6 * 6 ≤ r.before := Nat.div_mul_le_self _ _
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

private theorem trace_lengths {n L debt} {rs : List (Round n)} (trace : Trace n L debt rs)
    (initial : n ≤ L) :
    total Round.before rs + n ≤ total Round.after rs + L := by
  induction trace with
  | nil => simpa [total] using initial
  | cons r rest ih =>
    have h := ih r.fixedSize
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

private theorem excess_total {n : Nat} (rs : List (Round n)) :
    total (fun r => r.after - n) rs + n * rs.length = total Round.after rs := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    have h := r.fixedSize
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at *
    omega

/-- The finite-sample expected time-average bound, with denominators cleared.
All traces start with only live entries. `uniformSaving` is the sum of
`honest_rank_sum` over uniform honest choices conditional on each history;
adversarial choices use `Round.rankBound`. Here `honestTurns` counts
honest rounds across the sample (including multiplicity).
For equal-length traces its fraction is `1 - p` in the paper. -/
theorem average_load {n H honestTurns : Nat} (sample : List (List (Round n)))
    (valid : ∀ rs ∈ sample, Trace n n 0 rs)
    (uniformSaving : 2 * total (total Round.rank) sample + honestTurns * H ≤
      2 * total (total Round.before) sample) :
    8 * total (total Round.after) sample + honestTurns * H ≤
      12 * (n * total List.length sample) := by
  have charged := total_le sample
    (fun rs => 6 * total (fun r => r.after - n) rs)
    (fun rs => total Round.rank rs + total Round.before rs)
    (by intro rs mem; simpa using trace_charge (valid rs mem))
  have lengths := total_le sample (total Round.before) (total Round.after)
    (by intro rs mem; have h := trace_lengths (valid rs mem) (Nat.le_refl n); omega)
  let obsolete : List (Round n) → Nat := total (fun r => r.after - n)
  have excess : total obsolete sample +
      n * total List.length sample = total (total Round.after) sample := by
    rw [← total_mul, ← total_add]
    unfold total
    congr 1
    exact List.map_congr_left (fun rs _ => excess_total rs)
  rw [total_mul, total_add] at charged
  change 6 * total obsolete sample ≤ _ at charged
  omega

def Round.observation {n : Nat} (round : Round n) : Observation :=
  ⟨round.before, round.rank, round.honest⟩

/-- Appendix average-load bound under finite conditional uniform choices.
Regrouping the sampled rounds by their histories accounts for arbitrary
adversarial scheduling and history-dependent honest rank distributions. -/
theorem average_load_uniform {n H : Nat} (sample : List (List (Round n)))
    (valid : ∀ rs ∈ sample, Trace n n 0 rs)
    (groups : List (UniformGroup H))
    (uniform : (sample.flatMap fun rs => rs.map Round.observation).Perm
      (groups.flatMap UniformGroup.observations)) :
    8 * total (total Round.after) sample +
      total (fun rs => total (Observation.honestCount ∘ Round.observation) rs) sample * H ≤
      12 * (n * total List.length sample) := by
  have permutes (f : Observation → Nat) :
      total f (groups.flatMap UniformGroup.observations) =
      total (fun rs => total (f ∘ Round.observation) rs) sample := by
    have equality := perm_sum (uniform.map f).symm
    change total f _ = total f _ at equality
    rw [flat_total sample] at equality
    simpa only [total, List.map_map] using equality
  have saving := groups_saving groups
  dsimp only at saving
  rw [permutes Observation.rank, permutes Observation.before,
    permutes Observation.honestCount] at saving
  exact average_load sample valid saving

/-- The uniform honest-only special case is at most `11n/8`. -/
theorem average_load_all_honest {n : Nat} (sample : List (List (Round n)))
    (valid : ∀ rs ∈ sample, Trace n n 0 rs)
    (groups : List (UniformGroup n))
    (uniform : (sample.flatMap fun rs => rs.map Round.observation).Perm
      (groups.flatMap UniformGroup.observations))
    (honest : ∀ rs ∈ sample, ∀ r ∈ rs, r.honest = true) :
    8 * total (total Round.after) sample ≤ 11 * (n * total List.length sample) := by
  have counts (rs : List (Round n)) (all : ∀ r ∈ rs, r.honest = true) :
      total (Observation.honestCount ∘ Round.observation) rs = rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have h := all r (by simp)
      have t := ih (by intro x mem; exact all x (by simp [mem]))
      simp only [total, List.map_cons, List.sum_cons] at t ⊢
      simp [Round.observation, Observation.honestCount, h, t, Nat.add_comm]
  have equal : total (fun rs => total (Observation.honestCount ∘ Round.observation) rs) sample =
      total List.length sample := by
    unfold total
    congr 1
    exact List.map_congr_left (fun rs mem => counts rs (honest rs mem))
  have bound := average_load_uniform sample valid groups uniform
  rw [equal, Nat.mul_comm (total List.length sample)] at bound
  omega


/-- The queue and ownership at a round boundary of the fixed-size experiment. -/
structure OwnedQueue (α : Type) [DecidableEq α] (n H : Nat) where
  events : List (Event α)
  honestOwner : α → Bool
  validQueue : valid events
  population : Bridge.size events = n
  honestPopulation : ((Bridge.keys events).filter honestOwner).length = H

namespace OwnedQueue

variable {α : Type} [DecidableEq α] {n H : Nat}

private def honestRank (owner : α → Bool) (entry : Option α × Nat) : Option Nat :=
  match entry.1 with
  | none => none
  | some key => if owner key then some entry.2 else none

/-- Precisely the zero-based positions of those live pluses whose owner is honest. -/
def honestRanks (s : OwnedQueue α n H) : List Nat :=
  ((Bridge.tags s.events).zipIdx).filterMap (honestRank s.honestOwner)

omit [DecidableEq α] in
private theorem honestRanks_length_aux (owner : α → Bool) (q : List (Option α)) (i : Nat) :
    ((q.zipIdx i).filterMap (honestRank owner)).length =
      ((q.filterMap id).filter owner).length := by
  induction q generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simpa [List.zipIdx_cons, honestRank] using ih (i + 1)
    | some k =>
      rw [List.zipIdx_cons, List.filterMap_cons, List.filterMap_cons]
      by_cases h : owner k = true <;> simp [honestRank, h, ih]

theorem honestRanks_length (s : OwnedQueue α n H) : s.honestRanks.length = H := by
  rw [honestRanks, honestRanks_length_aux]
  exact s.honestPopulation

omit [DecidableEq α] in
private theorem honestRank_value {owner : α → Bool} {entry : Option α × Nat} {rank : Nat}
    (h : honestRank owner entry = some rank) : entry.2 = rank := by
  rcases entry with ⟨tag, rank'⟩
  cases tag with
  | none => simp [honestRank] at h
  | some k => by_cases own : owner k = true <;> simp_all [honestRank]

theorem honestRanks_nodup (s : OwnedQueue α n H) : s.honestRanks.Nodup := by
  let entries := (Bridge.tags s.events).zipIdx
  have different : entries.Pairwise (fun x y => x.2 ≠ y.2) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hlt
    change ((Bridge.tags s.events).zipIdx)[i].2 ≠
      ((Bridge.tags s.events).zipIdx)[j].2
    rw [List.getElem_zipIdx, List.getElem_zipIdx]
    simp
    omega
  exact different.filterMap (honestRank s.honestOwner)
    (by intro x y h a ha b hb; intro eq
        apply h
        rw [honestRank_value (Option.mem_iff.mp ha),
          honestRank_value (Option.mem_iff.mp hb), eq])

theorem honestRanks_bounded (s : OwnedQueue α n H) {i : Nat} (member : i ∈ s.honestRanks) :
    i < s.events.length := by
  obtain ⟨entry, hx, hh⟩ := List.mem_filterMap.mp member
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hx
  rw [← honestRank_value hh, ← eq, List.getElem_zipIdx]
  simpa using hj

private theorem at_least_population (s : OwnedQueue α n H) : n ≤ s.events.length := by
  have count := Bridge.entries_partition (Bridge.tags s.events)
  change (Bridge.tags s.events).length = Bridge.size s.events + _ at count
  rw [Bridge.tags_length, s.population] at count
  omega

end OwnedQueue

variable {α : Type} [DecidableEq α] {n H : Nat}

/-- One concrete round. The replacement is absent after deletion and has the
same owner as the spent key, while other owners stay fixed. -/
structure OwnedRound (s t : OwnedQueue α n H) where
  spent : α
  replacement : α
  left : List (Option α)
  right : List (Option α)
  atRank : Bridge.tags s.events = left ++ some spent :: right
  fresh : live (update s.events ⟨spent, false⟩) replacement = false
  sameOwner : t.honestOwner replacement = s.honestOwner spent
  ownersFixed : ∀ key, key ≠ replacement → t.honestOwner key = s.honestOwner key
  eventsEq : t.events = update (update s.events ⟨spent, false⟩) ⟨replacement, true⟩

/-- Any legal delete-and-replace sequence can be installed as a concrete
owned round. The next state assigns the new key to the spent key's owner. -/
theorem OwnedRound.exists_replacement (s : OwnedQueue α n H) {x y : α}
    (present : live s.events x = true)
    (fresh : live (update s.events ⟨x, false⟩) y = false) :
    ∃ t, ∃ step : OwnedRound s t, step.spent = x ∧ step.replacement = y := by
  let erased := update s.events ⟨x, false⟩
  let next := update erased ⟨y, true⟩
  let owner := fun z => if z = y then s.honestOwner x else s.honestOwner z
  have legalDelete : legal s.events ⟨x, false⟩ := present
  have legalInsert : legal erased ⟨y, true⟩ := fresh
  have member := (Bridge.mem_keys_tag s.events x).mp ((Bridge.mem_keys_iff s.events x).mpr present)
  obtain ⟨left, right, atRank⟩ := List.append_of_mem member
  have appendedValid := append_valid s.validQueue legalDelete
  have swept : Bridge.tags erased =
      Bridge.cleanMany (min 6 (s.events ++ [Event.mk x false]).length)
        (Bridge.tags (s.events ++ [⟨x, false⟩])) := by
    simpa [erased, update] using Bridge.tags_sweep _ appendedValid
  have absent : some y ∉ Bridge.tags erased := by
    intro marked
    have live := (Bridge.mem_keys_iff erased y).mp ((Bridge.mem_keys_tag erased y).mpr marked)
    rw [show QuHash.live erased y = false from fresh] at live
    contradiction
  have appendLive : Bridge.tags next = Bridge.tags erased ++ [some y] := by
    simp [next, update, Bridge.tags_append, Bridge.clear_absent _ _ absent, Bridge.fresh]
  have changeOwner : (Bridge.keys erased).filter owner = (Bridge.keys erased).filter s.honestOwner := by
    apply List.filter_congr
    intro key mem
    have ne : key ≠ y := by
      intro eq
      subst key
      exact absent ((Bridge.mem_keys_tag erased y).mp mem)
    simp [owner, ne]
  have lost :
      ((Bridge.keys erased).filter s.honestOwner).length +
        (if s.honestOwner x then 1 else 0) = ((Bridge.keys s.events).filter s.honestOwner).length := by
    unfold Bridge.keys
    rw [swept, Bridge.filteredCleanSize, Bridge.delete_tags atRank, atRank]
    cases hx : s.honestOwner x <;> simp [List.filterMap_append, hx] <;> omega
  have fixedOwners : ((Bridge.keys next).filter owner).length = H := by
    have equal : ((Bridge.keys next).filter owner).length =
        ((Bridge.keys erased).filter owner).length + (if s.honestOwner x then 1 else 0) := by
      cases hx : s.honestOwner x <;> simp [Bridge.keys, appendLive, List.filterMap_append, owner, hx]
    rw [equal, changeOwner, lost, s.honestPopulation]
  let t : OwnedQueue α n H :=
    ⟨next, owner, update_valid (update_valid s.validQueue legalDelete) legalInsert,
      (Bridge.replacement_size s.validQueue atRank fresh).trans s.population, fixedOwners⟩
  exact ⟨t, ⟨x, y, left, right, atRank, fresh, by simp [t, owner],
    by intro key ne; simp [t, owner, ne], rfl⟩, rfl, rfl⟩

def OwnedRound.summary {s t : OwnedQueue α n H} (step : OwnedRound s t)
    (minSize : 6 ≤ n) : Round n :=
  { before := s.events.length
    after := t.events.length
    debtBefore := Bridge.rankDebt (Bridge.tags s.events) 0
    debtAfter := Bridge.rankDebt (Bridge.tags t.events) 0
    rank := step.left.length
    honest := s.honestOwner step.spent
    fixedSize := t.at_least_population
    rankBound := by
      have len := congrArg List.length step.atRank
      simp at len
      omega
    account := by
      have length := Nat.le_trans minSize s.at_least_population
      have bridge := Bridge.average_round s.validQueue step.atRank step.fresh length
      dsimp only at bridge
      rw [← step.eventsEq] at bridge
      have count := Bridge.entries_partition (Bridge.tags t.events)
      change (Bridge.tags t.events).length = Bridge.size t.events + _ at count
      rw [Bridge.tags_length, t.population] at count
      rwa [show t.events.length - n = (Bridge.tags t.events).count none by omega] }

/-- Each branch records the concrete update and the equally likely continuation
samples. Its first round is built from the queue, rather than freely chosen. -/
structure Branch (s : OwnedQueue α n H) where
  next : OwnedQueue α n H
  step : OwnedRound s next
  continuation : List (List (Round n))

def Branch.sample {s : OwnedQueue α n H} (b : Branch s) (minSize : 6 ≤ n) :
    List (List (Round n)) :=
  b.continuation.map (b.step.summary minSize :: ·)

def Branch.observation {s : OwnedQueue α n H} (minSize : 6 ≤ n) (b : Branch s) :
    Observation :=
  (b.step.summary minSize).observation

/-- Finite conditional sampling with a common positive branching width.
Each node represents the full history at that point. Among its branches
marked honest, every honest live plus appears with the same multiplicity.
Adversarial choices and the chance of an honest turn may depend on the
entire path. Equal-size subtrees ensure that local uniformity is preserved
in the uniform sample of complete paths. -/
inductive Process (minSize : 6 ≤ n) (width : Nat) :
    OwnedQueue α n H → Nat → List (List (Round n)) → Prop where
  | done (s) : Process minSize width s 0 [[]]
  | step {s remaining} (branches : List (Branch s))
      (branchCount : branches.length = width)
      (children : ∀ b ∈ branches, Process minSize width b.next remaining b.continuation)
      (honestUniform : ∃ repeats,
        ((branches.map (Branch.observation minSize)).filter Observation.honest).Perm
          ((List.replicate repeats
            (s.honestRanks.map fun i => ⟨s.events.length, i, true⟩)).flatten)) :
      Process minSize width s (remaining + 1) (branches.flatMap fun b => b.sample minSize)


private def charge (H : Nat) (o : Observation) : Nat :=
  2 * o.rank + H * o.honestCount

private def credit (o : Observation) : Nat := 2 * o.before

private theorem charge_total (H : Nat) (obs : List Observation) :
    total (charge H) obs = 2 * total Observation.rank obs + H * total Observation.honestCount obs := by
  unfold charge
  rw [total_add, total_mul, total_mul]

private theorem group_budget (g : UniformGroup H) :
    total (charge H) g.observations ≤ total credit g.observations := by
  rw [charge_total]
  unfold credit
  rw [total_mul, Nat.mul_comm H]
  exact group_saving g

private theorem repeat_budget (g : UniformGroup H) (repeats : Nat) :
    total (charge H) ((List.replicate repeats g.observations).flatten) ≤
      total credit ((List.replicate repeats g.observations).flatten) := by
  induction repeats with
  | zero => simp [total]
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, total_append]
    exact Nat.add_le_add (group_budget g) ih

private theorem total_partition (p : T → Bool) (f : T → Nat) (xs : List T) :
    total f xs = total f (xs.filter p) + total f (xs.filter fun x => !(p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;>
      simp only [List.filter_cons, h, Bool.false_eq_true, if_false, if_true, Bool.not_true,
        Bool.not_false, total, List.map_cons, List.sum_cons] at ih ⊢ <;> omega

private theorem branch_budget {s : OwnedQueue α n H} (minSize : 6 ≤ n) (bs : List (Branch s))
    (uniform : ∃ repeats,
      ((bs.map (Branch.observation minSize)).filter Observation.honest).Perm
        ((List.replicate repeats
          (s.honestRanks.map fun i => ⟨s.events.length, i, true⟩)).flatten)) :
    total (charge H) (bs.map (Branch.observation minSize)) ≤
      total credit (bs.map (Branch.observation minSize)) := by
  obtain ⟨repeats, perm⟩ := uniform
  let g := UniformGroup.honest s.events.length s.honestRanks s.honestRanks_length
    s.honestRanks_nodup (fun _ mem => s.honestRanks_bounded mem)
  have good := repeat_budget g repeats
  have chargeEq := perm_sum (perm.map (charge H))
  have creditEq := perm_sum (perm.map credit)
  change total _ _ = total _ _ at chargeEq creditEq
  have good' : total (charge H) ((bs.map (Branch.observation minSize)).filter Observation.honest) ≤
      total credit ((bs.map (Branch.observation minSize)).filter Observation.honest) := by
    rw [chargeEq, creditEq]
    exact good
  have bad : total (charge H)
      ((bs.map (Branch.observation minSize)).filter fun o => !o.honest) ≤
      total credit ((bs.map (Branch.observation minSize)).filter fun o => !o.honest) := by
    apply total_le
    intro o mem
    obtain ⟨present, adversarial⟩ := List.mem_filter.mp mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp present
    have br := (b.step.summary minSize).rankBound
    have honest : (b.observation minSize).honest = false := by simpa using adversarial
    have isAdv : (b.step.summary minSize).honest = false := honest
    simp [charge, credit, Observation.honestCount, isAdv, Branch.observation, Round.observation]
    omega
  rw [total_partition Observation.honest (charge H), total_partition Observation.honest credit]
  exact Nat.add_le_add good' bad

private theorem branch_length {s : OwnedQueue α n H} (minSize : 6 ≤ n) (b : Branch s) :
    (b.sample minSize).length = b.continuation.length := by simp [Branch.sample]

private theorem total_flat_length (xs : List T) (f : T → List U) :
    (xs.flatMap f).length = total (fun x => (f x).length) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, List.flatMap_cons, ih]

theorem Process.sample_length {minSize : 6 ≤ n} {width T : Nat} {s : OwnedQueue α n H} {samples}
    (p : Process minSize width s T samples) : samples.length = width^T := by
  induction p with
  | done => simp
  | @step s remaining bs count children uniform ih =>
    rw [total_flat_length]
    have eq : total (fun b : Branch s => (b.sample minSize).length) bs =
        total (fun _ => width^remaining) bs := by
      unfold total
      congr 1
      apply List.map_congr_left
      intro b mem
      rw [branch_length, ih b mem]
    rw [eq, const_total, count, Nat.pow_succ, Nat.mul_comm]

theorem Process.horizon {minSize : 6 ≤ n} {width T : Nat} {s : OwnedQueue α n H} {samples}
    (p : Process minSize width s T samples) : ∀ rs ∈ samples, rs.length = T := by
  induction p with
  | done => simp
  | @step s remaining bs count children uniform ih =>
    intro rs member
    obtain ⟨b, mem, entry⟩ := List.mem_flatMap.mp member
    obtain ⟨suffix, legal, rfl⟩ := List.mem_map.mp entry
    simpa using congrArg Nat.succ (ih b mem suffix legal)

private theorem Process.traces {minSize : 6 ≤ n} {width T : Nat} {s : OwnedQueue α n H} {samples}
    (p : Process minSize width s T samples) :
    ∀ rs ∈ samples, Trace n s.events.length (Bridge.rankDebt (Bridge.tags s.events) 0) rs := by
  induction p with
  | done s =>
    intro rs member
    have empty : rs = [] := by simpa using member
    subst rs
    exact .nil _ _
  | @step s remaining bs count children uniform ih =>
    intro rs member
    obtain ⟨b, belongs, entry⟩ := List.mem_flatMap.mp member
    obtain ⟨suffix, legal, rfl⟩ := List.mem_map.mp entry
    exact .cons (b.step.summary minSize) (ih b belongs suffix legal)

private theorem sample_prefixed {s : OwnedQueue α n H} (minSize : 6 ≤ n) (b : Branch s)
    (f : Round n → Nat) :
    total (total f) (b.sample minSize) =
      b.continuation.length * f (b.step.summary minSize) + total (total f) b.continuation := by
  unfold Branch.sample
  let r := b.step.summary minSize
  generalize b.continuation = rs
  change total (total f) (rs.map (r :: ·)) = rs.length * f r + total (total f) rs
  induction rs with
  | nil => simp [total]
  | cons xs rs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

private theorem total_map_observations (f : Observation → Nat) {minSize : 6 ≤ n}
    {s : OwnedQueue α n H} (bs : List (Branch s)) :
    total f (bs.map (Branch.observation minSize)) =
      total (fun b => f (b.observation minSize)) bs := by
  simp [total, List.map_map, Function.comp_def]

private theorem node_budget {minSize : 6 ≤ n} {width remaining : Nat}
    {s : OwnedQueue α n H} (bs : List (Branch s))
    (size : ∀ b ∈ bs, b.continuation.length = width^remaining)
    (uniform : ∃ repeats,
      ((bs.map (Branch.observation minSize)).filter Observation.honest).Perm
        ((List.replicate repeats
          (s.honestRanks.map fun i => ⟨s.events.length, i, true⟩)).flatten))
    (childBudget : ∀ b ∈ bs,
      total (total (charge H ∘ Round.observation)) b.continuation ≤
        total (total (credit ∘ Round.observation)) b.continuation) :
    total (total (charge H ∘ Round.observation)) (bs.flatMap fun b => b.sample minSize) ≤
      total (total (credit ∘ Round.observation)) (bs.flatMap fun b => b.sample minSize) := by
  let sumFor (f : Observation → Nat) (b : Branch s) :=
    width^remaining * f (b.observation minSize) + total (total (f ∘ Round.observation)) b.continuation
  have split (f : Observation → Nat) :
      total (total (f ∘ Round.observation)) (bs.flatMap fun b => b.sample minSize) =
        total (sumFor f) bs := by
    rw [flat_total]
    unfold total
    congr 1
    apply List.map_congr_left
    intro b mem
    have bound := sample_prefixed minSize b (f ∘ Round.observation)
    rw [size b mem] at bound
    exact bound
  rw [split, split]
  unfold sumFor
  rw [total_add, total_add, total_mul, total_mul]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    have legal := branch_budget minSize bs uniform
    simpa only [total_map_observations] using legal
  · exact total_le _ _ _ childBudget

private theorem Process.budget {minSize : 6 ≤ n} {width T : Nat} {s : OwnedQueue α n H} {samples}
    (p : Process minSize width s T samples) :
    total (total (charge H ∘ Round.observation)) samples ≤
      total (total (credit ∘ Round.observation)) samples := by
  induction p with
  | done => simp [total]
  | @step s remaining bs count children uniform ih =>
    exact node_budget bs (fun b mem => (children b mem).sample_length) uniform ih

private theorem horizon_total {samples : List (List (Round n))} {T : Nat}
    (fixed : ∀ rs ∈ samples, rs.length = T) :
    total List.length samples = samples.length * T := by
  have equal : total List.length samples = total (fun _ => T) samples := by
    unfold total
    congr 1
    exact List.map_congr_left fixed
  rw [equal, const_total]

/-- The concrete average-load theorem for a positive number of rounds.
Each sample is a legal FIFO history and the policy's honest deletion is
uniformly distributed among the current honest live keys at every node.
After division by `8 * n * T * samples.length`, this is the paper's bound
with `1 − f = H / n` and `1 − p = honestTurns / (T * samples.length)`. -/
theorem average_load_process {minSize : 6 ≤ n} {width T : Nat}
    {s : OwnedQueue α n H} {samples : List (List (Round n))}
    (p : Process minSize width s T samples) (initial : s.events.length = n)
    (positiveWidth : 0 < width) (positiveHorizon : 0 < T) :
    0 < n * (samples.length * T) ∧
      8 * total (total Round.after) samples +
        total (total (Observation.honestCount ∘ Round.observation)) samples * H ≤
        12 * (n * (samples.length * T)) := by
  have nonempty : 0 < samples.length := by
    rw [p.sample_length]
    exact Nat.pow_pos positiveWidth
  refine ⟨Nat.mul_pos (by omega) (Nat.mul_pos nonempty positiveHorizon), ?_⟩
  have noDebt := Bridge.rankDebt_initial (initial.trans s.population.symm)
  have traced : ∀ rs ∈ samples, Trace n n 0 rs := by
    intro rs member
    simpa only [initial, noDebt] using p.traces rs member
  have charges := p.budget
  have fin : total (total (charge H ∘ Round.observation)) samples =
      2 * total (total Round.rank) samples +
        H * total (total (Observation.honestCount ∘ Round.observation)) samples := by
    have expand (rs : List (Round n)) :
        total (charge H ∘ Round.observation) rs =
          2 * total Round.rank rs + H * total (Observation.honestCount ∘ Round.observation) rs := by
      simp only [Function.comp_def, charge, Round.observation, total_add, total_mul]
    rw [← total_mul, ← total_mul, ← total_add]
    unfold total
    congr 1
    exact List.map_congr_left (fun rs _ => expand rs)
  have credits : total (total (credit ∘ Round.observation)) samples =
      2 * total (total Round.before) samples := by
    rw [← total_mul]
    unfold total
    congr 1
    exact List.map_congr_left (fun rs _ => total_mul rs Round.before 2)
  rw [fin, credits, Nat.mul_comm H] at charges
  have bound := average_load samples traced charges
  rwa [horizon_total p.horizon] at bound

private theorem Process.all_honest {minSize : 6 ≤ n} {width T : Nat}
    {s : OwnedQueue α n n} {samples} (p : Process minSize width s T samples) :
    ∀ rs ∈ samples, ∀ r ∈ rs, r.honest = true := by
  induction p with
  | done => simp
  | @step s remaining bs count children uniform ih =>
    intro rs member r inRound
    obtain ⟨b, belongs, entry⟩ := List.mem_flatMap.mp member
    obtain ⟨suffix, legal, rfl⟩ := List.mem_map.mp entry
    rcases List.mem_cons.mp inRound with equal | tail
    · subst r
      have all := List.length_filter_eq_length_iff.mp
        (s.honestPopulation.trans s.population.symm)
      have tag : some b.step.spent ∈ Bridge.tags s.events := by simp [b.step.atRank]
      exact all _ ((Bridge.mem_keys_tag _ _).mpr tag)
    · exact ih b belongs suffix legal r tail

/-- Uniform deletions with all keys honestly owned give average length
at most `11n/8` in the same concrete experiment. -/
theorem average_load_process_all_honest {minSize : 6 ≤ n} {width T : Nat}
    {s : OwnedQueue α n n} {samples : List (List (Round n))}
    (p : Process minSize width s T samples) (initial : s.events.length = n)
    (positiveWidth : 0 < width) (positiveHorizon : 0 < T) :
    0 < n * (samples.length * T) ∧
      8 * total (total Round.after) samples ≤ 11 * (n * (samples.length * T)) := by
  obtain ⟨positive, bound⟩ := average_load_process p initial positiveWidth positiveHorizon
  have counted (rs : List (Round n)) (all : ∀ r ∈ rs, r.honest = true) :
      total (Observation.honestCount ∘ Round.observation) rs = rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have h := all r (by simp)
      have t := ih (by intro x mem; exact all x (by simp [mem]))
      simp only [total, List.map_cons, List.sum_cons] at t ⊢
      simp [Round.observation, Observation.honestCount, h, t, Nat.add_comm]
  have equal : total (total (Observation.honestCount ∘ Round.observation)) samples =
      total List.length samples := by
    unfold total
    congr 1
    exact List.map_congr_left (fun rs mem => counted rs (p.all_honest rs mem))
  rw [equal, horizon_total p.horizon, Nat.mul_comm (samples.length * T) n] at bound
  exact ⟨positive, by omega⟩


/-- Positive linear expectation of natural observables on a finite set.
The target type and the outer probabilities are supplied by the caller,
so the probabilities need not be rational. -/
structure FiniteExpectation (count : Nat) (V : Type) [LE V] [Add V] where
  expected : (Fin count → Nat) → V
  constant : Nat → V
  preservesConstant : ∀ c, expected (fun _ => c) = constant c
  additive : ∀ f g, expected (fun i => f i + g i) = expected f + expected g
  mono : ∀ {f g}, (∀ i, f i ≤ g i) → expected f ≤ expected g

/-- An arbitrary outer probability law may mix deterministic contingent
policies. For each fixed outer choice, the inner process samples the honest
deletions. The common denominator is `width ^ T`, so positivity and
linearity of outer expectation transfer the bound with no restriction
to rational outer probabilities. -/
theorem average_load_process_mixture {count : Nat} {V : Type} [LE V] [Add V]
    (law : FiniteExpectation count V) {minSize : 6 ≤ n} {width T : Nat}
    {s : OwnedQueue α n H} (samples : Fin count → List (List (Round n)))
    (policies : ∀ i, Process minSize width s T (samples i))
    (initial : s.events.length = n) (positiveWidth : 0 < width) (positiveHorizon : 0 < T) :
    law.expected (fun i => 8 * total (total Round.after) (samples i)) +
      law.expected (fun i =>
        total (total (Observation.honestCount ∘ Round.observation)) (samples i) * H) ≤
      law.constant (12 * (n * (width^T * T))) := by
  rw [← law.additive, ← law.preservesConstant]
  apply law.mono
  intro i
  have period := (policies i).sample_length
  have bound := (average_load_process (policies i) initial positiveWidth positiveHorizon).2
  simpa only [period] using bound

end QuHash.Average
