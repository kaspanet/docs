import QuHash.Theorems

namespace QuHash.Wire

open Auth Binding

abbrev Bits := List Bool
abbrev Key (bits : Nat) := BitVec bits
abbrev Proof (bits : Nat) := Opening (Key bits) (Event (Key bits))
abbrev HashInput (bits : Nat) := Input (Key bits) (Event (Key bits))

/-- Big-endian fixed-width fields, including any leading zeros. -/
def word (x : BitVec width) : Bits := List.ofFn fun i : Fin width => x.getMsbD i.val

@[simp] theorem word_length (x : BitVec width) : (word x).length = width := by simp [word]

private theorem word_get (x : BitVec width) (i : Nat) (hi : i < (word x).length) :
    (word x)[i] = x.getMsbD i := by
  unfold word
  rw [List.getElem_ofFn]

private theorem word_injective {x y : BitVec width} (h : word x = word y) : x = y := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have hx : i < (word x).length := by simpa using hi
  have hy : i < (word y).length := by simpa using hi
  rw [← word_get x i hx, ← word_get y i hy]
  simp only [h]

def event (e : Event (Key bits)) : Bits := e.plus :: word e.key

@[simp] theorem event_length (e : Event (Key bits)) : (event e).length = bits + 1 := by
  simp [event]

private theorem event_injective {e f : Event (Key bits)} (h : event e = event f) : e = f := by
  cases e with
  | mk ek ep =>
    cases f with
    | mk fk fp =>
      obtain ⟨sign, key⟩ := List.cons.inj h
      cases sign
      cases word_injective key
      rfl

/-- The actual untagged bit strings in the paper. The three formats are
disjoint by length. `Fits` is required when interpreting a root's length. -/
def encodeHash (bits : Nat) : HashInput bits → Bits
  | .init => []
  | .link h e => word h ++ event e
  | .root h n t => word h ++ (word (BitVec.ofNat (bits + 3) n) ++ word t)

def admissible (bits : Nat) (bs : Bits) : Bool :=
  bs.length == 0 || bs.length == bits + (bits + 1) || bs.length == bits + (bits + 3 + bits)

@[simp] theorem encodeHash_admissible (x : HashInput bits) :
    admissible bits (encodeHash bits x) = true := by
  cases x <;> simp [admissible, encodeHash]

theorem encodeHash_injective {a b : HashInput bits}
    (ha : a.Fits (2 ^ (bits + 3))) (hb : b.Fits (2 ^ (bits + 3)))
    (h : encodeHash bits a = encodeHash bits b) : a = b := by
  have lengths := congrArg List.length h
  cases a <;> cases b <;>
    simp only [encodeHash, List.length_nil, List.length_append, word_length, event_length] at lengths
  all_goals try omega
  · rfl
  · obtain ⟨hp, he⟩ := List.append_inj h (by simp)
    rw [word_injective hp, event_injective he]
  · obtain ⟨hh, rest⟩ := List.append_inj h (by simp)
    obtain ⟨hn, ht⟩ := List.append_inj rest (by simp)
    have numbers := congrArg BitVec.toNat (word_injective hn)
    change _ < 2 ^ (bits + 3) at ha hb
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at numbers
    rw [word_injective hh, numbers, word_injective ht]

def typedHash (bits : Nat) (H : Bits → Key bits) : Hash (Key bits) (Key bits) :=
  fun input => H (encodeHash bits input)

/-- Parsing one word returns the remaining input unchanged. -/
private def readWord (width : Nat) (bs : Bits) : Option (BitVec width × Bits) :=
  let front := bs.take width
  if h : front.length = width then
    some ((BitVec.ofBoolListBE front).cast h, bs.drop width)
  else none

private theorem word_ofBits (bs : Bits) : word (BitVec.ofBoolListBE bs) = bs := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [word_get _ i hi, BitVec.getMsbD_ofBoolListBE]
  simp [List.getElem?_eq_getElem hj]

private theorem word_cast (x : BitVec width) (h : width = width') : word (x.cast h) = word x := by
  cases h
  simp

private theorem readWord_sound {bs rest : Bits} {x : BitVec width}
    (ok : readWord width bs = some (x, rest)) : word x ++ rest = bs := by
  unfold readWord at ok
  dsimp only at ok
  split at ok
  · cases Option.some.inj ok
    rw [word_cast, word_ofBits, List.take_append_drop]
  · contradiction

private theorem readWord_append (x : BitVec width) (rest : Bits) :
    readWord width (word x ++ rest) = some (x, rest) := by
  have take : (word x ++ rest).take width = word x := List.take_left' (word_length x)
  have drop : (word x ++ rest).drop width = rest := List.drop_left' (word_length x)
  have widthOK : ((word x ++ rest).take width).length = width := by rw [take, word_length]
  simp only [readWord, dif_pos widthOK, drop, Option.some.injEq, Prod.mk.injEq, and_true]
  exact word_injective (by rw [word_cast, word_ofBits, take])

private def events : List (Event (Key bits)) → Bits
  | [] => []
  | e :: es => event e ++ events es

private theorem events_length (es : List (Event (Key bits))) :
    (events es).length = es.length * (bits + 1) := by
  induction es with
  | nil => simp [events]
  | cons e es ih => simp [events, ih, Nat.add_mul, Nat.add_comm]

private def readEvents (bits : Nat) : Nat → Bits → Option (List (Event (Key bits)))
  | _, [] => some []
  | 0, _ :: _ => none
  | k+1, s :: bs => do
    let (x, rest) ← readWord bits bs
    let es ← readEvents bits k rest
    return ⟨x, s⟩ :: es

private theorem readEvents_roundtrip (es : List (Event (Key bits))) (k : Nat)
    (enough : es.length ≤ k) : readEvents bits k (events es) = some es := by
  induction es generalizing k with
  | nil => cases k <;> rfl
  | cons e es ih =>
    cases k with
    | zero => simp at enough
    | succ k =>
      have smaller : es.length ≤ k := by simpa using enough
      simp [events, event, readEvents, readWord_append, ih k smaller]

private theorem readEvents_sound {bs : Bits} {es : List (Event (Key bits))} (k : Nat)
    (ok : readEvents bits k bs = some es) : events es = bs := by
  induction k generalizing bs es with
  | zero =>
    cases bs with
    | nil => cases Option.some.inj ok; rfl
    | cons => contradiction
  | succ k ih =>
    cases bs with
    | nil => cases Option.some.inj ok; rfl
    | cons s bs =>
      cases hr : readWord bits bs with
      | none => simp [readEvents, hr] at ok
      | some entry =>
        obtain ⟨x, rest⟩ := entry
        cases he : readEvents bits k rest with
        | none => simp [readEvents, hr, he] at ok
        | some q =>
          have eq : ⟨x, s⟩ :: q = es := by simpa [readEvents, hr, he] using ok
          rw [← eq, events, ih he]
          exact congrArg (s :: ·) (readWord_sound hr)

def serialize (o : Proof bits) : Bits := word o.head ++ events o.events

/-- The containing frame supplies the end of the bit string. Each event
consumes one sign and one key, so input length is sufficient recursion fuel. -/
def parse (bits : Nat) (bs : Bits) : Option (Proof bits) := do
  let (h, rest) ← readWord bits bs
  let q ← readEvents bits rest.length rest
  return ⟨h, q⟩

/-- Count every key read, including the final unsuccessful read of a
truncated event. Fuel exhaustion and end-of-frame perform no word read. -/
private def readEventsMetered (bits : Nat) :
    Nat → Bits → Option (List (Event (Key bits))) × Nat
  | _, [] => (some [], 0)
  | 0, _ :: _ => (none, 0)
  | fuel+1, sign :: rest =>
    match readWord bits rest with
    | none => (none, 1)
    | some (key, tail) =>
      let (result, reads) := readEventsMetered bits fuel tail
      (result.map fun es => ⟨key, sign⟩ :: es, reads + 1)

private theorem readEventsMetered_eq (bits fuel : Nat) (bs : Bits) :
    (readEventsMetered bits fuel bs).1 = readEvents bits fuel bs := by
  induction fuel generalizing bs with
  | zero => cases bs <;> rfl
  | succ fuel ih =>
    cases bs with
    | nil => rfl
    | cons sign rest =>
      cases hw : readWord bits rest with
      | none => simp [readEventsMetered, readEvents, hw]
      | some item =>
        obtain ⟨key, tail⟩ := item
        have smaller := ih tail
        rcases next : readEventsMetered bits fuel tail with ⟨result, reads⟩
        simp only [next, Prod.fst] at smaller
        cases result <;> simp [readEventsMetered, readEvents, hw, next, ← smaller]

private theorem readEventsMetered_bound (bits fuel : Nat) (bs : Bits) :
    (readEventsMetered bits fuel bs).2 ≤ fuel := by
  induction fuel generalizing bs with
  | zero => cases bs <;> simp [readEventsMetered]
  | succ fuel ih =>
    cases bs with
    | nil => simp [readEventsMetered]
    | cons sign rest =>
      cases hw : readWord bits rest with
      | none => simp [readEventsMetered, hw]
      | some item =>
        obtain ⟨key, tail⟩ := item
        simpa [readEventsMetered, hw] using Nat.succ_le_succ (ih tail)

/-- Parse the same wire format, counting fixed-width word reads. -/
def meteredParse (bits : Nat) (bs : Bits) : Option (Proof bits) × Nat :=
  match readWord bits bs with
  | none => (none, 1)
  | some (head, rest) =>
    let (result, reads) := readEventsMetered bits rest.length rest
    (result.map fun events => ⟨head, events⟩, reads + 1)

theorem meteredParse_eq (bits : Nat) (bs : Bits) :
    (meteredParse bits bs).1 = parse bits bs := by
  cases hw : readWord bits bs with
  | none => simp [meteredParse, parse, hw]
  | some item =>
    obtain ⟨head, rest⟩ := item
    have same := readEventsMetered_eq bits rest.length rest
    rcases hm : readEventsMetered bits rest.length rest with ⟨result, reads⟩
    simp only [hm, Prod.fst] at same
    cases result <;> simp [meteredParse, parse, hw, hm, ← same]

theorem meteredParse_bound (bits : Nat) (bs : Bits) :
    (meteredParse bits bs).2 ≤ bs.length + 1 := by
  cases hw : readWord bits bs with
  | none => simp [meteredParse, hw]
  | some item =>
    obtain ⟨head, rest⟩ := item
    have suffix := congrArg List.length (readWord_sound hw)
    simp at suffix
    have count := readEventsMetered_bound bits rest.length rest
    simp [meteredParse, hw]
    omega

theorem parse_serialize (o : Proof bits) : parse bits (serialize o) = some o := by
  cases o with
  | mk h q =>
    have enough : q.length ≤ (events q).length := by
      rw [events_length, Nat.mul_add, Nat.mul_one]
      omega
    simp [parse, serialize, readWord_append, readEvents_roundtrip q _ enough]

private theorem readEventsMetered_roundtrip (es : List (Event (Key bits))) (fuel : Nat)
    (enough : es.length ≤ fuel) : readEventsMetered bits fuel (events es) = (some es, es.length) := by
  induction es generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons e es ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have smaller : es.length ≤ fuel := by simpa using enough
      simp [events, event, readEventsMetered, readWord_append, ih fuel smaller]

theorem meteredParse_serialize (o : Proof bits) :
    meteredParse bits (serialize o) = (some o, o.events.length + 1) := by
  cases o with
  | mk h q =>
    have enough : q.length ≤ (events q).length := by
      rw [events_length, Nat.mul_add, Nat.mul_one]
      omega
    simp [meteredParse, serialize, readWord_append, readEventsMetered_roundtrip q _ enough]

theorem serialize_of_parse {bs : Bits} {o : Proof bits} (ok : parse bits bs = some o) :
    serialize o = bs := by
  cases hr : readWord bits bs with
  | none => simp [parse, hr] at ok
  | some entry =>
    obtain ⟨h, rest⟩ := entry
    cases hq : readEvents bits rest.length rest with
    | none => simp [parse, hr, hq] at ok
    | some q =>
      have eq : (⟨h, q⟩ : Proof bits) = o := by simpa [parse, hr, hq] using ok
      rw [← eq]
      change word h ++ events q = bs
      rw [readEvents_sound _ hq]
      exact readWord_sound hr

theorem serialize_length (o : Proof bits) :
    (serialize o).length = bits + o.events.length * (bits + 1) := by
  simp [serialize, events_length]

theorem parsed_events_le {bs : Bits} {o : Proof bits} (ok : parse bits bs = some o) :
    o.events.length ≤ bs.length := by
  rw [← serialize_of_parse ok, serialize_length, Nat.mul_add, Nat.mul_one]
  omega

def verify (bits : Nat) (H : Bits → Key bits) (C : Key bits) (bs : Bits) :
    Option ((Key bits → Bool) × State (Key bits) (Key bits)) := do
  let o ← parse bits bs
  if o.events.length < 2 ^ (bits + 3) then importOpening (typedHash bits H) C o else none

theorem verify_spec {H : Bits → Key bits} {C bs S s} :
    verify bits H C bs = some (S, s) ↔
      ∃ o, serialize o = bs ∧ o.events.length < 2 ^ (bits + 3) ∧
        valid o.events ∧ digest (typedHash bits H) o = C ∧
        S = live o.events ∧ s = restore (typedHash bits H) o := by
  constructor
  · intro ok
    cases hp : parse bits bs with
    | none => simp [verify, hp] at ok
    | some o =>
      by_cases fit : o.events.length < 2 ^ (bits + 3)
      · have accept : importOpening (typedHash bits H) C o = some (S, s) := by
          simpa [verify, hp, fit] using ok
        exact ⟨o, serialize_of_parse hp, fit, importOpening_spec.mp accept⟩
      · simp [verify, hp, fit] at ok
  · rintro ⟨o, rfl, fit, ho⟩
    simp [verify, parse_serialize, fit, importOpening_spec.mpr ho]

theorem honest_verify {H : Bits → Key bits} {η s S} (hist : History (typedHash bits H) η s S) :
    verify bits H (commit (typedHash bits H) s) (serialize (opening s)) = some (S, s) := by
  have width := length_field_fits bits s.events (queue_length hist)
  have fit : (opening s).events.length < 2 ^ (bits + 3) := by
    change s.events.length < 2 ^ (bits + 3)
    omega
  simp [verify, parse_serialize, fit, honest_import hist]

structure VerificationCosts where
  wordReads : Nat
  linkHashes : Nat
  rootHashes : Nat
  dictionaryOps : Nat

/-- Meter both stages of the wire verifier. Malformed frames and frames
with an unrepresentable length stop before reconstruction. -/
def meteredVerify (bits : Nat) (H : Bits → Key bits) (C : Key bits) (bs : Bits) :
    Option ((Key bits → Bool) × State (Key bits) (Key bits)) × VerificationCosts :=
  let (parsed, reads) := meteredParse bits bs
  match parsed with
  | none => (none, ⟨reads, 0, 0, 0⟩)
  | some o =>
    if o.events.length < 2 ^ (bits + 3) then
      let (result, cost) := meteredImport (typedHash bits H) C o
      (result, ⟨reads, cost.linkHashes, cost.rootHashes, cost.dictionaryOps⟩)
    else (none, ⟨reads, 0, 0, 0⟩)

theorem meteredVerify_eq (bits : Nat) (H : Bits → Key bits) (C : Key bits) (bs : Bits) :
    (meteredVerify bits H C bs).1 = verify bits H C bs := by
  have same := meteredParse_eq bits bs
  rcases out : meteredParse bits bs with ⟨parsed, reads⟩
  simp only [out, Prod.fst] at same
  cases parsed with
  | none => simp [meteredVerify, verify, out, ← same]
  | some o =>
    by_cases fit : o.events.length < 2 ^ (bits + 3) <;>
      simp [meteredVerify, verify, importOpening, out, ← same, fit]

theorem meteredVerify_honest {H : Bits → Key bits} {η s S}
    (hist : History (typedHash bits H) η s S) :
    let run := meteredVerify bits H (commit (typedHash bits H) s) (serialize (opening s))
    run.1 = some (S, s) ∧ run.2.wordReads = s.events.length + 1 ∧
      run.2.linkHashes = s.events.length ∧ run.2.rootHashes = 1 ∧
      run.2.dictionaryOps ≤ 8 * Bridge.size s.events := by
  have width := length_field_fits bits s.events (queue_length hist)
  have fit : (opening s).events.length < 2 ^ (bits + 3) := by
    change s.events.length < 2 ^ (bits + 3)
    omega
  change s.events.length < 2 ^ (bits + 3) at fit
  simpa [meteredVerify, meteredParse_serialize, fit, opening] using honest_import_cost hist

theorem honest_opening_size {H : Bits → Key bits} {η s S} (hist : History (typedHash bits H) η s S) :
    (serialize (opening s)).length ≤ 3 * (Bridge.size s.events + 1) * (bits + 1) := by
  rw [serialize_length]
  change bits + s.events.length * (bits + 1) ≤ 3 * (Bridge.size s.events + 1) * (bits + 1)
  calc
    _ ≤ (s.events.length + 1) * (bits + 1) := by rw [Nat.add_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by have space := queue_length hist; omega)

theorem honest_update_fits {H : Bits → Key bits} {η s S} (hist : History (typedHash bits H) η s S)
    {e : Event (Key bits)} (allowed : S e.key = !e.plus) :
    (publicUpdate (typedHash bits H) s e).1.length < 2 ^ (bits + 3) := by
  have extended := (publicUpdate_correct hist allowed).1
  have len := congrArg State.length (history_consistent extended)
  change (publicUpdate (typedHash bits H) s e).1.events.length = _ at len
  rw [← len]
  exact Nat.lt_of_succ_lt (length_field_fits bits _ (queue_length extended))

theorem honest_intermediate_fits {H : Bits → Key bits} {η s S}
    (hist : History (typedHash bits H) η s S) (e : Event (Key bits)) (i : Nat) :
    (Cost.runPlan s.events ((Cost.updatePlan s.events e).take i)).length < 2 ^ (bits + 3) :=
  Nat.lt_of_le_of_lt (Cost.updatePlan_prefix_length _ _ _) (length_field_fits bits _ (queue_length hist))

theorem verify_honest_prefixes {H : Bits → Key bits} {η s S S' t}
    (hist : History (typedHash bits H) η s S)
    (accept : verify bits H (commit (typedHash bits H) s) (serialize (opening s)) = some (S', t))
    (δ : List (Event (Key bits))) (legalEdits : LegalFrom S δ) :
    S' = S ∧ ∃ trace, observations (typedHash bits H) t δ = some trace ∧ trace.length = δ.length + 1 ∧
      ∀ k ≤ δ.length, trace[k]? = some (commit (typedHash bits H)
        ((δ.take k).foldl (directStep (typedHash bits H)) s)) := by
  rw [honest_verify hist] at accept
  cases Option.some.inj accept
  exact honest_restart_prefixes hist (honest_import hist) δ legalEdits

/-- The reduction takes two parsed openings. It returns the exact bit strings
that can be submitted to the hash family's collision game. -/
def extractBits (bits : Nat) (H : Bits → Key bits) (a b : Proof bits) : Option (Bits × Bits) :=
  (extract (typedHash bits H) a b).map fun p => (encodeHash bits p.1, encodeHash bits p.2)

theorem extractBits_spec {H : Bits → Key bits} {a b : Proof bits}
    (ha : a.events.length < 2 ^ (bits + 3)) (hb : b.events.length < 2 ^ (bits + 3))
    (h : ExtractsCollision (typedHash bits H) a b) :
    ∃ x y, extractBits bits H a b = some (x, y) ∧ x ≠ y ∧ H x = H y := by
  obtain ⟨p, found, coll⟩ := h
  obtain ⟨fitA, fitB⟩ := extract_fits _ _ _ ha hb found
  exact ⟨encodeHash bits p.1, encodeHash bits p.2, by simp [extractBits, found],
    fun eq => coll.1 (encodeHash_injective fitA fitB eq), coll.2⟩

/-- The collision finder consumes the adversary's two serialized outputs.
It can run without deciding whether the adversary won the binding game. -/
def reduce (bits : Nat) (H : Bits → Key bits) (left right : Bits) : Option (Bits × Bits) := do
  let a ← parse bits left
  let b ← parse bits right
  extractBits bits H a b

structure ReductionCosts where
  wordReads : Nat
  linkHashes : Nat
  comparisons : Nat

/-- The binding adversary's postprocessing parses up to two openings,
hashes each link once, compares the root inputs and cached links, and
encodes the resulting pair. No binding-game verification is needed. -/
def meteredReduce (bits : Nat) (H : Bits → Key bits) (left right : Bits) :
    Option (Bits × Bits) × ReductionCosts :=
  let (a, readsA) := meteredParse bits left
  match a with
  | none => (none, ⟨readsA, 0, 0⟩)
  | some a =>
    let (b, readsB) := meteredParse bits right
    match b with
    | none => (none, ⟨readsA + readsB, 0, 0⟩)
    | some b =>
      let (result, work) := meteredExtract (typedHash bits H) a b
      (result.map fun (x, y) => (encodeHash bits x, encodeHash bits y),
        ⟨readsA + readsB, work.linkHashes, work.comparisons⟩)

theorem meteredReduce_eq (bits : Nat) (H : Bits → Key bits) (left right : Bits) :
    (meteredReduce bits H left right).1 = reduce bits H left right := by
  have sameL := meteredParse_eq bits left
  have sameR := meteredParse_eq bits right
  rcases hl : meteredParse bits left with ⟨a, la⟩
  rcases hr : meteredParse bits right with ⟨b, lb⟩
  simp only [hl, hr, Prod.fst] at sameL sameR
  cases a <;> cases b <;> simp [meteredReduce, reduce, extractBits, extract, hl, hr, ← sameL, ← sameR]

/-- Bounds on every run, including malformed or adversarially long frames.
There is no allocation or loop indexed by the maximum encodable length. -/
theorem meteredReduce_bound (bits : Nat) (H : Bits → Key bits) (left right : Bits) :
    let work := (meteredReduce bits H left right).2
    let length := left.length + right.length
    work.wordReads ≤ length + 2 ∧
      work.linkHashes ≤ length ∧ work.comparisons ≤ length + 1 := by
  have ca := meteredParse_bound bits left
  have cb := meteredParse_bound bits right
  have sameL := meteredParse_eq bits left
  have sameR := meteredParse_eq bits right
  rcases hl : meteredParse bits left with ⟨a, la⟩
  rcases hr : meteredParse bits right with ⟨b, lb⟩
  simp only [hl, hr, Prod.fst, Prod.snd] at ca cb sameL sameR
  cases a with
  | none => simp [meteredReduce, hl]; omega
  | some a =>
    cases b with
    | none => simp [meteredReduce, hl, hr]; omega
    | some b =>
      have ta := parsed_events_le sameL.symm
      have tb := parsed_events_le sameR.symm
      obtain ⟨hashes, comparisons⟩ := meteredExtract_cost (typedHash bits H) a b
      simp only [meteredReduce, hl, hr, hashes]
      have cmp := Nat.min_le_left a.events.length b.events.length
      omega

theorem reduce_admissible {H : Bits → Key bits} {left right x y}
    (out : reduce bits H left right = some (x, y)) :
    admissible bits x = true ∧ admissible bits y = true := by
  cases ha : parse bits left with
  | none => simp [reduce, ha] at out
  | some a =>
    cases hb : parse bits right with
    | none => simp [reduce, ha, hb] at out
    | some b =>
      cases hs : extract (typedHash bits H) a b with
      | none => simp [reduce, ha, hb, extractBits, hs] at out
      | some p =>
        have eq : (encodeHash bits p.1, encodeHash bits p.2) = (x, y) := by
          simpa [reduce, ha, hb, extractBits, hs] using out
        cases eq
        exact ⟨encodeHash_admissible _, encodeHash_admissible _⟩

theorem distinct_accepted_reduce {H : Bits → Key bits} {C left right A B s t}
    (ha : verify bits H C left = some (A, s)) (hb : verify bits H C right = some (B, t))
    (distinct : left ≠ right) :
    ∃ x y, reduce bits H left right = some (x, y) ∧ x ≠ y ∧ H x = H y := by
  obtain ⟨a, rfl, fitA, specA⟩ := verify_spec.mp ha
  obtain ⟨b, rfl, fitB, specB⟩ := verify_spec.mp hb
  have ne : a ≠ b := fun eq => distinct (congrArg serialize eq)
  have extracted := accepted_openings_collision
    (importOpening_spec.mpr specA) (importOpening_spec.mpr specB) ne
  simpa [reduce, parse_serialize] using extractBits_spec fitA fitB extracted

theorem binding_reduce {H : Bits → Key bits} {C left right A B s t}
    (ha : verify bits H C left = some (A, s)) (hb : verify bits H C right = some (B, t))
    (distinctSets : A ≠ B) :
    ∃ x y, reduce bits H left right = some (x, y) ∧ x ≠ y ∧ H x = H y := by
  apply distinct_accepted_reduce ha hb
  intro eq
  rw [← eq, ha] at hb
  exact distinctSets (congrArg Prod.fst (Option.some.inj hb))

/-- An authenticated candidate restores the exact state or yields a concrete
collision with the honest opening. Exact state equality implies equality on
all legal continuations simultaneously. -/
theorem checkpoint_reduce {H : Bits → Key bits} {η s S bs A t}
    (hist : History (typedHash bits H) η s S)
    (accept : verify bits H (commit (typedHash bits H) s) bs = some (A, t)) :
    (A = S ∧ t = s) ∨
      ∃ x y, reduce bits H (serialize (opening s)) bs = some (x, y) ∧ x ≠ y ∧ H x = H y := by
  have honest := honest_verify hist
  by_cases same : serialize (opening s) = bs
  · rw [← same, honest] at accept
    cases Option.some.inj accept
    exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (distinct_accepted_reduce honest accept same)

end QuHash.Wire
