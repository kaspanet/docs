import QuHash.Decoded
import QuHash.Space
import QuHash.Credit

namespace QuHash.Bridge

variable {α : Type} [DecidableEq α]

/-- Concrete edit relation. The step bit records whether the event was a deletion. -/
def StepWithBudget (budget : Nat) (q : List (Event α)) (d : Bool) (q' : List (Event α)) : Prop :=
  ∃ e, d = !e.plus ∧ valid q ∧ legal q e ∧ q' = updateWithBudget budget q e

abbrev Step := StepWithBudget (α := α) 6

/-- The dictionary's keep/discard decision acts exactly like rotating a live
tag and dropping an obsolete tag. -/
theorem tags_scan {q : List (Event α)} (hq : valid q) :
    tags (scan q) = cleanTags (tags q) := by
  cases q with
  | nil => rfl
  | cons e q =>
    simp only [scan, keep_head_iff hq, tags]
    by_cases h : e.plus = true ∧ e.key ∉ q.map Event.key
    · have he := (signs_isEmpty_iff q e.key).mpr h.2
      have ha : some e.key ∉ tags q := fun ht => h.2 (tag_source ht)
      simp [h.1, he, mark, h.2, cleanTags, tags_append, clear_absent _ _ ha, fresh]
    · have he : ¬(e.plus = true ∧ (signs q e.key).isEmpty = true) := by
        intro he
        exact h ⟨he.1, (signs_isEmpty_iff q e.key).mp he.2⟩
      have hfalse : (e.plus && (signs q e.key).isEmpty) ≠ true :=
        fun hc => he (Bool.and_eq_true_iff.mp hc)
      simp only [if_neg hfalse, mark, if_neg h, cleanTags]

theorem tags_sweep (k : Nat) {q : List (Event α)} (hq : valid q) :
    tags (sweep k q) = cleanMany k (tags q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    change tags (sweep k (scan q)) = cleanMany k (cleanTags (tags q))
    rw [ih (scan_valid hq), tags_scan hq]

private theorem clear_count (ts : List (Option α)) (x : α) :
    (ts.map (clear x)).count none = ts.count none + ts.count (some x) := by
  induction ts with
  | nil => rfl
  | cons v ts ih =>
    cases v with
    | none => simp [clear, ih] <;> omega
    | some y =>
      by_cases h : y = x <;> simp [clear, h, ih] <;> omega

private theorem drop_map_append (ts : List (Option α)) (x : α) (v : Option α)
    (m : Nat) (hm : m ≤ ts.length) :
    ((ts.map (clear x) ++ [v]).drop m) = (ts.drop m).map (clear x) ++ [v] := by
  induction m generalizing ts with
  | zero => rfl
  | succ m ih =>
    cases ts with
    | nil => simp at hm
    | cons a as =>
      exact ih as (by simpa using hm)

private theorem drop_count_le (ts : List (Option α)) (m : Nat) (v : Option α) :
    (ts.drop m).count v ≤ ts.count v := by
  induction m generalizing ts with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    cases ts with
    | nil => simp
    | cons a as =>
      change (as.drop m).count v ≤ (a :: as).count v
      apply Nat.le_trans (ih as)
      simp only [List.count_cons]
      split <;> omega

private theorem append_credit (q : List (Event α)) (e : Event α)
    (hl : e.plus = true → legal q e) (m : Nat) (hm : m ≤ q.length) :
    pending m (tags (q ++ [e])) ≤ pending m (tags q) + (if e.plus then 0 else 2) := by
  have hm' : m ≤ (tags q).length := by simpa using hm
  rw [tags_append]
  unfold pending
  rw [drop_map_append _ _ _ _ hm', List.count_append, clear_count]
  cases hp : e.plus with
  | false =>
    have h := Nat.le_trans (drop_count_le (tags q) m (some e.key)) (one_tag q e.key)
    simp [fresh, hp] <;> omega
  | true =>
    have ha : live q e.key = false := by simpa [legal, hp] using hl hp
    have hx : some e.key ∉ tags q := by
      intro ht
      have hx := (mem_keys_iff q e.key).mp ((mem_keys_tag q e.key).mpr ht)
      simp_all
    have hz : (tags q).count (some e.key) = 0 := List.count_eq_zero.mpr hx
    have hd := drop_count_le (tags q) m (some e.key)
    simp [fresh, hp] <;> omega

def activeDeletions (q : List (Event α)) : Nat := q.countP fun e => !e.plus

/-- The paper's counting observation holds for every alternating queue,
including parsed queues whose oldest sign for a key is a minus. -/
theorem length_le_live_add_active (q : List (Event α)) (hv : valid q) :
    q.length ≤ size q + 2 * activeDeletions q := by
  suffices count : ∀ rev : List (Event α), valid rev.reverse →
      pending 0 (tags rev.reverse) ≤ 2 * activeDeletions rev.reverse by
    have bound := count q.reverse (by simpa using hv)
    have partition := entries_partition (tags q)
    simp only [List.reverse_reverse, pending, List.drop_zero] at bound
    change (tags q).length = size q + _ at partition
    rw [tags_length] at partition
    omega
  intro rev
  induction rev with
  | nil => simp [pending, tags, activeDeletions]
  | cons e rev ih =>
    simp only [List.reverse_cons]
    intro validAppend
    have old := ih (valid_prefix validAppend)
    have growth := append_credit rev.reverse e (legal_plus_of_valid_append validAppend) 0 (Nat.zero_le _)
    cases hp : e.plus <;> simp [activeDeletions, hp] at * <;> omega

private theorem sweep_size (k : Nat) {q : List (Event α)} (hq : valid q) :
    size (sweep k q) = size q := by
  unfold size keys
  rw [tags_sweep _ hq, clean_size]

/-- A single deletion loses at most one live key, and insertion loses none. -/
theorem live_step {budget q d q'} (h : StepWithBudget (α := α) budget q d q') :
    size q ≤ size q' + (if d then 1 else 0) := by
  obtain ⟨e, rfl, hv, hl, rfl⟩ := h
  have before := entries_partition (tags q)
  have after := entries_partition (tags (q ++ [e]))
  change (tags q).length = size q + _ at before
  change (tags (q ++ [e])).length = size (q ++ [e]) + _ at after
  simp only [tags_length, List.length_append, List.length_cons, List.length_nil] at before after
  have credit := append_credit q e (fun _ => hl) 0 (Nat.zero_le _)
  simp only [pending, List.drop_zero] at credit
  cases hp : e.plus with
  | false =>
    simp [updateWithBudget, hp, sweep_size _ (append_valid hv hl)]
    simp [hp] at credit
    omega
  | true =>
    simp [updateWithBudget, hp]
    simp [hp] at credit
    omega

private theorem scan_active (q : List (Event α)) (m : Nat) (hm : m ≤ q.length) :
    m - 1 ≤ (scan q).length ∧
      activeDeletions ((scan q).drop (m - 1)) ≤ activeDeletions (q.drop m) := by
  cases q with
  | nil => simp [scan, activeDeletions] at hm ⊢; omega
  | cons e q =>
    by_cases keep : (e.plus && (minusCount q e.key == 0)) = true
    · have plus := (Bool.and_eq_true_iff.mp keep).1
      simp only [scan, if_pos keep]
      cases m with
      | zero => simp [activeDeletions, plus]
      | succ m =>
        have h : m ≤ q.length := by simpa using hm
        simp [List.drop_append_of_le_length h, activeDeletions, plus]
        omega
    · cases m with
      | zero => simp [scan, keep, activeDeletions, List.countP_cons]
      | succ m =>
        simpa [scan, keep] using (show m ≤ q.length from by simpa using hm)

private theorem sweep_active (k : Nat) (q : List (Event α)) (m : Nat) (hm : m ≤ q.length) :
    m - k ≤ (sweep k q).length ∧
      activeDeletions ((sweep k q).drop (m - k)) ≤ activeDeletions (q.drop m) := by
  induction k generalizing q m with
  | zero => exact ⟨hm, Nat.le_refl _⟩
  | succ k ih =>
    obtain ⟨length, count⟩ := scan_active q m hm
    obtain ⟨length', count'⟩ := ih (scan q) (m - 1) length
    rw [show m - (k + 1) = (m - 1) - k by omega, sweep]
    exact ⟨length', Nat.le_trans count' count⟩

/-- Track a marked prefix through an interval. After its uninspected entries,
only new deletions can increase the number of minus events. -/
private theorem interval_active {budget a es b}
    (run : Space.Path (StepWithBudget (α := α) budget) a es b)
    (marked : Nat) (limit : marked ≤ a.length) :
    let m := marked - budget * es.count true
    m ≤ b.length ∧ activeDeletions (b.drop m) ≤ activeDeletions (a.drop marked) + es.count true := by
  induction run with
  | nil => simp [limit]
  | @snoc es b d c prev edit ih =>
    dsimp only at ih ⊢
    obtain ⟨e, rfl, _, _, rfl⟩ := edit
    let m := marked - budget * es.count true
    obtain ⟨hm, count⟩ : m ≤ b.length ∧
        activeDeletions (b.drop m) ≤ activeDeletions (a.drop marked) + es.count true := ih
    have hlen : m ≤ (b ++ [e]).length := by simp; omega
    have appended : ((b ++ [e]).drop m) = b.drop m ++ [e] := List.drop_append_of_le_length hm
    cases hp : e.plus with
    | true =>
      simpa [m, updateWithBudget, hp] using
        (show m ≤ (b ++ [e]).length ∧ activeDeletions ((b ++ [e]).drop m) ≤
            activeDeletions (a.drop marked) + es.count true from
          ⟨hlen, by simpa [appended, activeDeletions, hp] using count⟩)
    | false =>
      let k := min budget (b ++ [e]).length
      have swept := sweep_active k (b ++ [e]) m hlen
      have eqm : marked - budget * (es.count true + 1) = m - k := by
        dsimp [k, m]
        rw [Nat.mul_add, Nat.mul_one]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      simp only [hp, Bool.not_false, List.count_cons_self, updateWithBudget, Bool.false_eq_true,
        if_false]
      rw [eqm]
      refine ⟨swept.1, Nat.le_trans swept.2 ?_⟩
      simpa [appended, activeDeletions, hp, Nat.add_assoc] using Nat.add_le_add_right count 1

theorem active_after_coverage {budget a es b}
    (run : Space.Path (StepWithBudget (α := α) budget) a es b)
    (covered : a.length ≤ budget * es.count true) : activeDeletions b ≤ es.count true := by
  simpa [Nat.sub_eq_zero_of_le covered, activeDeletions] using
    (interval_active run a.length (Nat.le_refl _)).2

theorem interval_bound {budget a es b}
    (run : Space.Path (StepWithBudget (α := α) budget) a es b)
    (covered : a.length ≤ budget * es.count true) : b.length ≤ size b + 2 * es.count true := by
  have h := active_after_coverage run covered
  cases run with
  | nil =>
    have empty : a = [] := by simpa using covered
    subst a
    simp [size, keys, tags]
  | snoc prior edit =>
    obtain ⟨e, _, hv, hl, rfl⟩ := edit
    have observation := length_le_live_add_active _ (updateWithBudget_valid budget hv hl)
    omega

/-- If more minuses survive than were appended after the first deletion, that
deletion's marker lay beyond every inspection in the interval. -/
private theorem surviving_minus {budget a m es b}
    (first : StepWithBudget (α := α) budget a true m)
    (rest : Space.Path (StepWithBudget budget) m es b) (survives : es.count true < activeDeletions b) :
    budget * (es.count true + 1) ≤ a.length := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨e, flag, _, _, rfl⟩ := first
  have hp : e.plus = false := by cases h : e.plus <;> simp [h] at flag ⊢
  let k := min budget (a ++ [e]).length
  let left := (a ++ [e]).length - k
  have swept := sweep_active k (a ++ [e]) (a ++ [e]).length (Nat.le_refl _)
  have limit : left ≤ (updateWithBudget budget a e).length := by
    simpa [left, k, updateWithBudget, hp] using swept.1
  have clean : activeDeletions ((updateWithBudget budget a e).drop left) = 0 := by
    simpa [left, k, updateWithBudget, hp, activeDeletions] using swept.2
  have covered : left ≤ budget * es.count true := by
    dsimp [left, k]
    rw [Nat.mul_add, Nat.mul_one] at small
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have h := (interval_active rest left limit).2
  rw [Nat.sub_eq_zero_of_le covered, List.drop_zero, clean, Nat.zero_add] at h
  omega

/-- The uniform upper bound in the sharp cleanup threshold theorem.
The ratio is expressed with a natural numerator and denominator. -/
theorem queue_length_of_budget {budget ds q}
    (h : Space.Path (StepWithBudget (α := α) budget) [] ds q)
    (den gap : Nat) (closure : (den + gap) * (2 * den + gap) ≤ gap * (den * budget)) :
    den * q.length ≤ (den + gap) * size q := by
  apply Space.queue_length_of_budget List.length size activeDeletions budget den gap closure
      (fun edit => live_step edit)
      (fun path => active_after_coverage path (Nat.zero_le _)) _
      (fun edit path => surviving_minus edit path) h
  intro es b path
  apply length_le_live_add_active
  cases path with
  | nil => exact valid_empty
  | snoc _ edit =>
    obtain ⟨e, _, hv, hl, rfl⟩ := edit
    exact updateWithBudget_valid budget hv hl

/-- The upper half of the sharp threshold, expressed as a rational cut.
The quadratic at `num / den` must be nonpositive. Together with
`Passes.sharp_lower` on `[1, 2]`, this states the exact coefficient
without requiring a real-number or square-root library. -/
theorem queue_length_of_quadratic {budget ds q}
    (h : Space.Path (StepWithBudget (α := α) budget) [] ds q)
    (den num : Nat) (geOne : den ≤ num)
    (quadratic : num*num + num*den + budget*(den*den) ≤ budget*(num*den)) :
    den * q.length ≤ num * size q := by
  let gap := num - den
  have sum : den + gap = num := by dsimp [gap]; omega
  have replace : budget*(num*den) = budget*(den*den) + gap*(den*budget) := calc
    budget*(num*den) = budget*((den+gap)*den) := by rw [sum]
    _ = _ := by
      rw [Nat.add_mul, Nat.mul_add]
      congr 1
      ac_rfl
  have close : (den + gap) * (2 * den + gap) ≤ gap * (den * budget) := by
    have second : 2 * den + gap = num + den := by omega
    rw [sum, second, Nat.mul_add]
    rw [replace] at quadratic
    omega
  simpa only [sum] using queue_length_of_budget h den gap close

/-- The paper's Queue length lemma with six inspections. -/
theorem queue_length {ds q} (h : Space.Path (Step (α := α)) [] ds q) :
    q.length ≤ 2 * size q := by
  simpa using queue_length_of_budget h 1 1 (by decide)

/-- Entries and the deletion count used to compute the next scheduled budget. -/
abbrev ScheduledQueue (α : Type) := List (Event α) × Nat

/-- The paper's floor schedule through the first `i` deletions. -/
def scheduledInspections (numerator denominator i : Nat) : Nat :=
  i * numerator / denominator

/-- A deletion at index `i` scans the increment of the cumulative budget. -/
def scheduledBudget (u v i : Nat) : Nat :=
  scheduledInspections u v (i + 1) - scheduledInspections u v i

/-- The deletion counter modulo the denominator determines the next cap. -/
theorem scheduledBudget_mod (u : Nat) {v : Nat} (strict : 0 < v) (i : Nat) :
    scheduledBudget u v (i % v) = scheduledBudget u v i := by
  have extend (j : Nat) : scheduledInspections u v (j + v) =
      scheduledInspections u v j + u := by
    unfold scheduledInspections
    rw [Nat.add_mul, Nat.add_mul_div_left _ _ strict]
  have periodic (j : Nat) : scheduledBudget u v (j + v) = scheduledBudget u v j := by
    unfold scheduledBudget
    rw [show j+v+1 = (j+1)+v by omega, extend, extend]
    omega
  have repeated (n : Nat) : scheduledBudget u v (i % v + v*n) =
      scheduledBudget u v (i % v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, periodic, ih]
  simpa only [Nat.mod_add_div] using (repeated (i / v)).symm

/-- Same FIFO rule, with the increment of the floor schedule as the cap. -/
def ScheduledStep (u v : Nat) (q : ScheduledQueue α) (d : Bool)
    (q' : ScheduledQueue α) : Prop :=
  ∃ e, d = !e.plus ∧ valid q.1 ∧ legal q.1 e ∧
    q' = let i := q.2 + (if e.plus then 0 else 1)
      (updateWithBudget (scheduledInspections u v i - scheduledInspections u v q.2)
        q.1 e, i)

private theorem scheduled_mono {u v i j : Nat} (h : i ≤ j) :
    scheduledInspections u v i ≤ scheduledInspections u v j := by
  by_cases zero : v = 0
  · simp [scheduledInspections, zero]
  · unfold scheduledInspections
    exact (Nat.le_div_iff_mul_le (by omega)).mpr
      (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_right u h))

private theorem scheduled_count {u v : Nat} {a b : ScheduledQueue α} {es}
    (run : Space.Path (ScheduledStep u v) a es b) :
    b.2 = a.2 + es.count true := by
  induction run with
  | nil => simp
  | snoc prior edit ih =>
    obtain ⟨e, rfl, _, _, rfl⟩ := edit
    cases h : e.plus <;> simp [h, ih, Nat.add_assoc]

private theorem interval_scheduled {u v a es b}
    (run : Space.Path (ScheduledStep (α := α) u v) a es b)
    (marked : Nat) (limit : marked ≤ a.1.length) :
    let left := marked - (scheduledInspections u v b.2 - scheduledInspections u v a.2)
    left ≤ b.1.length ∧
      activeDeletions (b.1.drop left) ≤ activeDeletions (a.1.drop marked) + es.count true := by
  induction run with
  | nil => simp [limit]
  | @snoc es b d c prior edit ih =>
    dsimp only at ih ⊢
    obtain ⟨e, rfl, _, _, rfl⟩ := edit
    let s := scheduledInspections u v a.2
    let t := scheduledInspections u v b.2
    let m := marked - (t - s)
    obtain ⟨hm, count⟩ : m ≤ b.1.length ∧
        activeDeletions (b.1.drop m) ≤ activeDeletions (a.1.drop marked) + es.count true := ih
    have hlen : m ≤ (b.1 ++ [e]).length := by simp; omega
    have appended : ((b.1 ++ [e]).drop m) = b.1.drop m ++ [e] :=
      List.drop_append_of_le_length hm
    cases hp : e.plus with
    | true =>
      simp only [hp, if_true, Nat.add_zero, Nat.sub_self, updateWithBudget,
        Bool.not_true, List.count_cons_of_ne (by decide : false ≠ true)]
      change m ≤ (b.1 ++ [e]).length ∧
        activeDeletions ((b.1 ++ [e]).drop m) ≤ activeDeletions (a.1.drop marked) + es.count true
      exact ⟨hlen, by simpa [appended, activeDeletions, hp] using count⟩
    | false =>
      let next := scheduledInspections u v (b.2 + 1)
      let k := min (next - t) (b.1 ++ [e]).length
      have swept := sweep_active k (b.1 ++ [e]) m hlen
      have st : s ≤ t := scheduled_mono (by have h := scheduled_count prior; omega)
      have tn : t ≤ next := scheduled_mono (by omega)
      have eqm : marked - (next - s) = m - k := by
        dsimp only [m, k]
        omega
      simp only [hp, if_false, Bool.false_eq_true, Bool.not_false, List.count_cons_self,
        updateWithBudget]
      change (marked - (next - s)) ≤ (sweep k (b.1 ++ [e])).length ∧ _
      rw [eqm]
      exact ⟨swept.1, Nat.le_trans swept.2
        (by simpa [appended, activeDeletions, hp, Nat.add_assoc] using Nat.add_le_add_right count 1)⟩

private theorem scheduled_floor_loss {u v i j : Nat} (vPos : 0 < v) (order : i ≤ j) :
    u * (j-i) ≤ v * (scheduledInspections u v j - scheduledInspections u v i) + v := by
  have qi := Nat.mod_add_div (i*u) v
  have qj := Nat.mod_add_div (j*u) v
  have rem := Nat.mod_lt (j*u) vPos
  have diff := Nat.sub_add_cancel (scheduled_mono (u := u) (v := v) order)
  have h := congrArg (v*·) diff
  change v*((scheduledInspections u v j - scheduledInspections u v i) +
    scheduledInspections u v i) = v*scheduledInspections u v j at h
  rw [Nat.mul_add] at h
  have span := congrArg (·*u) (Nat.sub_add_cancel order)
  change (j-i+i)*u = j*u at span
  rw [Nat.add_mul, Nat.mul_comm (j-i) u] at span
  change (i*u)%v + v*scheduledInspections u v i = i*u at qi
  change (j*u)%v + v*scheduledInspections u v j = j*u at qj
  omega

private theorem scheduled_survival {u v a m es b} (vPos : 0 < v)
    (first : ScheduledStep (α := α) u v a true m)
    (rest : Space.Path (ScheduledStep u v) m es b)
    (survives : es.count true < activeDeletions b.1) :
    u * (es.count true + 1) ≤ v * a.1.length + v := by
  obtain ⟨e, flag, _, _, rfl⟩ := first
  have hp : e.plus = false := by cases h : e.plus <;> simp [h] at flag ⊢
  let s := scheduledInspections u v a.2
  let t := scheduledInspections u v (a.2 + 1)
  let finish := scheduledInspections u v b.2
  let k := min (t - s) (a.1 ++ [e]).length
  let left := (a.1 ++ [e]).length - k
  have swept := sweep_active k (a.1 ++ [e]) (a.1 ++ [e]).length (Nat.le_refl _)
  have limit : left ≤ (updateWithBudget (t-s) a.1 e).length := by
    simpa [left, k, updateWithBudget, hp] using swept.1
  have clean : activeDeletions ((updateWithBudget (t-s) a.1 e).drop left) = 0 := by
    simpa [left, k, updateWithBudget, hp, activeDeletions] using swept.2
  have index := scheduled_count rest
  simp [hp] at index
  have ordered : a.2 ≤ b.2 := by omega
  have st : s ≤ t := scheduled_mono (by omega)
  have tf : t ≤ finish := scheduled_mono (by omega)
  have tail := (interval_scheduled rest left (by
    change left ≤ (updateWithBudget _ a.1 e).length
    simpa [hp,t,s] using limit)).2
  simp only [hp, if_false, Bool.false_eq_true, Prod.fst, Prod.snd] at tail
  change activeDeletions (b.1.drop (left - (finish-t))) ≤
    activeDeletions ((updateWithBudget (t-s) a.1 e).drop left) + es.count true at tail
  have actual : finish - s ≤ a.1.length := by
    by_cases enough : finish - s ≤ a.1.length
    · exact enough
    · have covered : left ≤ finish - t := by
        dsimp only [left, k]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [Nat.sub_eq_zero_of_le covered, List.drop_zero, clean, Nat.zero_add] at tail
      omega
  have rounded := scheduled_floor_loss (u := u) (v := v) vPos ordered
  rw [show b.2 - a.2 = es.count true + 1 by omega] at rounded
  change u*(es.count true + 1) ≤ v*(finish-s)+v at rounded
  exact Nat.le_trans rounded (Nat.add_le_add_right (Nat.mul_le_mul_left v actual) v)

/-- The additive space bound for the paper's rational floor schedule.
`u/v` is the budget, `(den+gap)/den` is the space coefficient, and
`slack/den` is the additive constant. The two inequalities are the
paper's coefficient and rounding conditions with denominators cleared. -/
theorem queue_length_of_floor_schedule {u v den gap slack : Nat} (vPos : 0 < v)
    (ratePositive : v*(den+gap) < den*u)
    (ratio : 2*den*(v*(den+gap)) ≤ gap*(den*u - v*(den+gap)))
    (roundingAbsorbed : 2*den*(v*slack + den*v) ≤ slack*(den*u - v*(den+gap)))
    {ds q} (history : Space.Path (ScheduledStep (α := α) u v) ([], 0) ds q) :
    den*q.1.length ≤ (den+gap)*size q.1+slack := by
  apply Space.queue_length_of_rounded_budget (fun q => q.1.length)
    (fun q => size q.1) (fun q => activeDeletions q.1) u v den gap slack v
    ratePositive ratio roundingAbsorbed _ _ _ (scheduled_survival vPos) history
  · intro a d b edit
    obtain ⟨e, flag, hv, hl, out⟩ := edit
    apply live_step
    refine ⟨e, flag, hv, hl, ?_⟩
    exact congrArg Prod.fst out
  · intro es b path
    simpa [activeDeletions] using (interval_scheduled path 0 (Nat.zero_le _)).2
  · intro es b path
    apply length_le_live_add_active
    cases path with
    | nil => exact valid_empty
    | snoc _ edit =>
      obtain ⟨e, _, hv, hl, rfl⟩ := edit
      exact updateWithBudget_valid _ hv hl

end QuHash.Bridge
