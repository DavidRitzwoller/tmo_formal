import ELU.Probability.Gaussian.GramMatrices.GramBlockMarginals
import TMO.Shared.PairSums.EqualPairBound

open TMO
open ELU Matrix Finset

-- Only diagonal entries of the reference matrix are nonzero.
-- The off-diagonal envelope alone then suffices.
example {I : Type*} [Fintype I] [DecidableEq I] {p : ℝ} (hp : 0 ≤ p)
    (f : I → I → I → I → ℝ) (h : ∀ i j k l, f i j k l = f i j l k)
    (hb : ∀ i j, i ≠ j → |f i j i j| ≤ p) :
    |quadPart sameOffPair f| ≤
      2 * (Fintype.card I * (Fintype.card I * p)) / (Fintype.card I : ℝ) ^ 4 := by
  have hs (i : I) : #{j | j ≠ i ∧ (1 : Matrix I I ℝ) i j ≠ 0} ≤ 0 := by
    simp [Matrix.one_apply, eq_comm (a := i)]
  simpa using quadPart_sameOffPair_bound (fun i j ↦ (1 : Matrix I I ℝ) i j) f
    hs hp hp h hb (fun i j hij _ ↦ hb i j hij)
