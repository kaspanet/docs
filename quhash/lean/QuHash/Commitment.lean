import QuHash.Probability

namespace QuHash.Commitment

/-- The digest and private opening state produced with fixed committer coins
and public parameters. Opening may use its own coins. -/
structure Scheme (Message Coins OpeningCoins Digest PrivateState Opening : Type) where
  commit : Message → Coins → Digest × PrivateState
  openWith : PrivateState → OpeningCoins → Opening
  verify : Digest → Message → Opening → Bool

variable {M R O D S P : Type}

def digestHash (scheme : Scheme M R O D S P) (coins : R) (message : M) : D :=
  (scheme.commit message coins).1

def honestOpening (scheme : Scheme M R O D S P) (coins : R) (openCoins : O)
    (message : M) : P :=
  scheme.openWith (scheme.commit message coins).2 openCoins

/-- Fixing the commitment coins gives a hash. Every pair of distinct
colliding messages yields two honestly verifiable openings to its digest. -/
theorem collision_to_openings (scheme : Scheme M R O D S P)
    (correct : ∀ m r o, scheme.verify (digestHash scheme r m) m
      (honestOpening scheme r o m) = true)
    (coins : R) (leftCoins rightCoins : O)
    {left right : M} (distinct : left ≠ right)
    (collision : digestHash scheme coins left = digestHash scheme coins right) :
    let digest := digestHash scheme coins left
    left ≠ right ∧
      scheme.verify digest left (honestOpening scheme coins leftCoins left) = true ∧
      scheme.verify digest right (honestOpening scheme coins rightCoins right) = true := by
  exact ⟨distinct, correct left coins leftCoins, collision.symm ▸ correct right coins rightCoins⟩

/-- The finite-sample reduction also bounds collision advantage by the
two-opening advantage under the same outcome law. -/
theorem collision_advantage (scheme : Scheme M R O D S P)
    (correct : ∀ m r o, scheme.verify (digestHash scheme r m) m
      (honestOpening scheme r o m) = true)
    [DecidableEq M] [DecidableEq D]
    (sample : List (R × O × O × M × M)) :
    Probability.wins (fun (r, _, _, left, right) =>
        decide (left ≠ right ∧ digestHash scheme r left = digestHash scheme r right)) sample ≤
      Probability.wins (fun (r, ol, or, left, right) =>
        decide (left ≠ right ∧
          scheme.verify (digestHash scheme r left) left (honestOpening scheme r ol left) = true ∧
          scheme.verify (digestHash scheme r left) right (honestOpening scheme r or right) = true))
        sample := by
  apply Probability.wins_mono _ sample
  rintro ⟨r, ol, or, left, right⟩ success
  obtain ⟨distinct, equal⟩ := of_decide_eq_true success
  exact decide_eq_true (collision_to_openings scheme correct r ol or distinct equal)

end QuHash.Commitment
