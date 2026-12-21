import TMO.Regret.FeasibleTransfer.FourRows.Margins.MarginalRectangle
import ELU.Probability.Gaussian.Comparison.GramCovarianceContraction

open TMO
open ELU Matrix

-- With a fixed cross block the first variations cancel exactly,
-- even when the two threshold events and the marginal shifts differ.
example {d : ℕ} (w v : Fin d → ℝ) (δ ε : ℝ)
    {A B A' B' R : Matrix (Fin 2) (Fin 2) ℝ} {a t r e : ℝ}
    (h : MarginalCorner A B R a r t) (ha : 0 < a) (hr : 0 ≤ r) (ht : 1 < t)
    (hh : A'.IsHermitian) (hk : B'.IsHermitian) (hz : 0 ≤ e)
    (hi : ∀ i j, |A' i j - A i j| ≤ e) (hj : ∀ i j, |B' i j - B i j| ≤ e)
    (hu : 2 * (e / a) ≤ 3 / 4) :
    let E := weightedGramEvent w δ (0 : Fin 2) 1
    let F := weightedGramEvent v ε (0 : Fin 2) 1
    let u := noiseSize d 2 (e / a) 1
    |marginalRectangle A B A' B' R R R E F| ≤
      3 * (marginalRemainderConstant a * r ^ 2 * u ^ 2) := by
  have hd : EuclideanBound (R - R) 0 := euclideanBound_of_sum_sq (by simp)
  simpa using marginalRectangle_bound h h h ha hr ht le_rfl hd hd
    (measurableSet_weightedGramEvent w δ (0 : Fin 2) 1)
    (measurableSet_weightedGramEvent v ε (0 : Fin 2) 1)
    (weightedGramEvent_even _ _ _ _) (weightedGramEvent_even _ _ _ _) hh hk hz hi hj
    (by simpa using hu)
