import Init

/-! Binding of the two-ended hash chain. The tagged input type models the
paper's injective encoding. The hash function itself can be arbitrary. -/

namespace QuHash.Binding

inductive Input (D E : Type) where
  | init
  | link (previous : D) (event : E)
  | root (head : D) (length : Nat) (tail : D)
  deriving DecidableEq

structure Opening (D E : Type) where
  head : D
  events : List E
  deriving DecidableEq

variable {D E : Type}

def chain (H : Input D E → D) (head : D) (events : List E) : D :=
  events.foldl (fun previous event => H (.link previous event)) head

@[simp] theorem chain_append (H : Input D E → D) (head : D) (xs ys : List E) :
    chain H head (xs ++ ys) = chain H (chain H head xs) ys := by
  simp [chain, List.foldl_append]

def digest (H : Input D E → D) (o : Opening D E) : D :=
  H (.root o.head o.events.length (chain H o.head o.events))

def Collision (H : Input D E → D) (p : Input D E × Input D E) : Prop :=
  p.1 ≠ p.2 ∧ H p.1 = H p.2

/-- Roots must fit the fixed-width length field. The other inputs have no
variable-width field. -/
def Input.Fits (bound : Nat) : Input D E → Prop
  | .root _ n _ => n < bound
  | _ => True

/-- A collision on typed inputs maps to a collision under an injective
encoding. The wire format proves injectivity on its representable inputs. -/
theorem collision_encode {Bytes : Type} (encode : Input D E → Bytes)
    (inj : ∀ ⦃x y⦄, encode x = encode y → x = y) (hash : Bytes → D)
    {p : Input D E × Input D E} (h : Collision (fun x => hash (encode x)) p) :
    encode p.1 ≠ encode p.2 ∧ hash (encode p.1) = hash (encode p.2) :=
  ⟨fun eq => h.1 (inj eq), h.2⟩

/-- Cache the preimage of each link, most recent first. The counter charges
one query at the single call site of the hash oracle. -/
private structure Trace (D E : Type) where
  tail : D
  inputs : List (D × E)
  queries : Nat

private def record (H : Input D E → D) (head : D) : List E → Trace D E
  | [] => ⟨head, [], 0⟩
  | e :: earlier =>
    let t := record H head earlier
    ⟨H (.link t.tail e), (t.tail, e) :: t.inputs, t.queries + 1⟩

private theorem record_tail (H : Input D E → D) (h : D) (xs : List E) :
    (record H h xs).tail = chain H h xs.reverse := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [List.reverse_cons, chain_append]
    change H (.link (record H h xs).tail e) = H (.link (chain H h xs.reverse) e)
    rw [ih]

private theorem record_queries (H : Input D E → D) (h : D) (xs : List E) :
    (record H h xs).queries = xs.length := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp [record, ih]

private theorem record_length (H : Input D E → D) (h : D) (xs : List E) :
    (record H h xs).inputs.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp [record, ih]

private def rootInput (H : Input D E → D) (o : Opening D E) : Input D E :=
  .root o.head o.events.length (record H o.head o.events.reverse).tail

private theorem digest_root (H : Input D E → D) (o : Opening D E) :
    digest H o = H (rootInput H o) := by simp [digest, rootInput, record_tail]

/-- Queries for extracting and then independently checking the reported pair.
Extraction hashes only the links. Checking a reported collision adds two
hash queries, regardless of which input format the pair uses. -/
def extractionQueries (H : Input D E → D) (a b : Opening D E) : Nat :=
  (record H a.head a.events.reverse).queries +
    (record H b.head b.events.reverse).queries + 2

theorem extractionQueries_eq (H : Input D E → D) (a b : Opening D E) :
    extractionQueries H a b = a.events.length + b.events.length + 2 := by
  simp [extractionQueries, record_queries]

variable [DecidableEq D] [DecidableEq E]

/-- Walk backward to the latest distinct pair and count the cache comparisons. -/
private def compareMetered : List (D × E) → List (D × E) → Option (Input D E × Input D E) × Nat
  | x :: xs, y :: ys =>
    if x = y then
      let result := compareMetered xs ys
      (result.1, result.2 + 1)
    else (some (.link x.1 x.2, .link y.1 y.2), 1)
  | _, _ => (none, 0)

private def compareInputs (xs ys : List (D × E)) : Option (Input D E × Input D E) :=
  (compareMetered xs ys).1

private theorem compareInputs_cons (x y : D × E) (xs ys : List (D × E)) :
    compareInputs (x :: xs) (y :: ys) = if x = y then compareInputs xs ys
      else some (.link x.1 x.2, .link y.1 y.2) := by
  by_cases same : x = y <;> simp [compareInputs, compareMetered, same]

private theorem compare_cost (xs ys : List (D × E)) :
    (compareMetered xs ys).2 ≤ min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [compareMetered]
  | cons x xs ih =>
    cases ys with
    | nil => simp [compareMetered]
    | cons y ys =>
      have bound := ih ys
      by_cases same : x = y <;> simp [compareMetered, same] <;> omega

private theorem compareInputs_fit {bound : Nat} {xs ys : List (D × E)} {p}
    (found : compareInputs xs ys = some p) : p.1.Fits bound ∧ p.2.Fits bound := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [compareInputs, compareMetered] at found
  | cons x xs ih =>
    cases ys with
    | nil => simp [compareInputs, compareMetered] at found
    | cons y ys =>
      by_cases same : x = y
      · exact ih (by simpa [compareInputs, compareMetered, same] using found)
      · have hp := Option.some.inj (by simpa [compareInputs, compareMetered, same] using found)
        cases hp
        exact ⟨trivial, trivial⟩

private theorem compare_correct (H : Input D E → D) (h k : D) (xs ys : List E)
    (lengths : xs.length = ys.length)
    (tails : (record H h xs).tail = (record H k ys).tail) :
    match compareInputs (record H h xs).inputs (record H k ys).inputs with
    | some p => Collision H p
    | none => h = k ∧ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨tails, rfl⟩
    | cons => simp at lengths
  | cons x xs ih =>
    cases ys with
    | nil => simp at lengths
    | cons y ys =>
      let a := (record H h xs).tail
      let b := (record H k ys).tail
      simp only [record, compareInputs_cons]
      change (match (if (a, x) = (b, y) then
        compareInputs (record H h xs).inputs (record H k ys).inputs
        else some (Input.link a x, Input.link b y)) with
        | some p => Collision H p
        | none => h = k ∧ x :: xs = y :: ys)
      by_cases eq : (a, x) = (b, y)
      · rw [if_pos eq]
        have prev : a = b := congrArg Prod.fst eq
        have eventEq : x = y := congrArg Prod.snd eq
        have smaller := ih ys (by simpa using lengths) prev
        cases cmp : compareInputs (record H h xs).inputs (record H k ys).inputs with
        | some p => simpa only [cmp] using smaller
        | none =>
          simp only [cmp] at smaller
          exact ⟨smaller.1, by rw [eventEq, smaller.2]⟩
      · rw [if_neg eq]
        refine ⟨fun same => eq ?_, tails⟩
        obtain ⟨hp, he⟩ := Input.link.inj same
        exact Prod.ext hp he

structure ExtractionCosts where
  linkHashes : Nat
  comparisons : Nat

/-- Compute the traces once. The root comparison is charged once and each
position of the backward comparison is charged at most once. -/
def meteredExtract (H : Input D E → D) (a b : Opening D E) :
    Option (Input D E × Input D E) × ExtractionCosts :=
  let ta := record H a.head a.events.reverse
  let tb := record H b.head b.events.reverse
  let ra : Input D E := .root a.head a.events.length ta.tail
  let rb : Input D E := .root b.head b.events.length tb.tail
  let hashes := ta.queries + tb.queries
  if ra = rb then
    let cmp := compareMetered ta.inputs tb.inputs
    (cmp.1, ⟨hashes, cmp.2 + 1⟩)
  else (some (ra, rb), ⟨hashes, 1⟩)

def extract (H : Input D E → D) (a b : Opening D E) : Option (Input D E × Input D E) :=
  (meteredExtract H a b).1

private theorem extract_eq (H : Input D E → D) (a b : Opening D E) :
    extract H a b = if rootInput H a = rootInput H b then
      compareInputs (record H a.head a.events.reverse).inputs (record H b.head b.events.reverse).inputs
      else some (rootInput H a, rootInput H b) := by
  unfold extract meteredExtract rootInput
  dsimp only
  split <;> rfl

theorem meteredExtract_cost (H : Input D E → D) (a b : Opening D E) :
    (meteredExtract H a b).2.linkHashes = a.events.length + b.events.length ∧
    (meteredExtract H a b).2.comparisons ≤ 1 + min a.events.length b.events.length := by
  have h := compare_cost (record H a.head a.events.reverse).inputs
    (record H b.head b.events.reverse).inputs
  simp only [record_length, List.length_reverse] at h
  unfold meteredExtract
  dsimp only
  split <;> simp [record_queries] <;> omega

theorem extract_fits (H : Input D E → D) (a b : Opening D E) {bound : Nat}
    (ha : a.events.length < bound) (hb : b.events.length < bound) {p}
    (found : extract H a b = some p) : p.1.Fits bound ∧ p.2.Fits bound := by
  rw [extract_eq] at found
  split at found
  · exact compareInputs_fit found
  · cases Option.some.inj found
    exact ⟨ha, hb⟩

theorem extract_spec (H : Input D E → D) (a b : Opening D E)
    (equalDigest : digest H a = digest H b) :
    match extract H a b with
    | some p => Collision H p
    | none => a = b := by
  rw [extract_eq]
  by_cases roots : rootInput H a = rootInput H b
  · rw [if_pos roots]
    obtain ⟨_, hl, ht⟩ := Input.root.inj roots
    have result := compare_correct H a.head b.head a.events.reverse b.events.reverse
      (by simpa using hl) ht
    cases cmp : compareInputs (record H a.head a.events.reverse).inputs
        (record H b.head b.events.reverse).inputs with
    | some p => simpa only [cmp] using result
    | none =>
      simp only [cmp] at result
      have eventEq : a.events = b.events := by
        simpa using congrArg List.reverse result.2
      cases a with
      | mk ah ae =>
        cases b with
        | mk bh be =>
          have headEq : ah = bh := result.1
          change ae = be at eventEq
          cases headEq
          cases eventEq
          rfl
  · rw [if_neg roots]
    exact ⟨roots, by simpa only [digest_root] using equalDigest⟩

/-- Pointwise reduction. It works for every hash key and all adversary coins.
No injectivity assumption on a finite-output hash is used. -/
theorem extract_of_distinct (H : Input D E → D) (a b : Opening D E)
    (distinct : a ≠ b) (equalDigest : digest H a = digest H b) :
    ∃ p, extract H a b = some p ∧ Collision H p := by
  have spec := extract_spec H a b equalDigest
  cases eq : extract H a b with
  | none => exact False.elim (distinct (by simpa only [eq] using spec))
  | some p => exact ⟨p, rfl, by simpa only [eq] using spec⟩

end QuHash.Binding
