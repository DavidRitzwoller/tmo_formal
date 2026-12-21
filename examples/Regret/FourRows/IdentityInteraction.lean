import TMO.Regret.FeasibleTransfer.FourRows.Signs.IdentityInteraction

open TMO
open ELU Matrix MeasureTheory

-- Keep the original symmetric thresholds on both margins.
-- The two margins can use different thresholds and weights.
example {d : ℕ} (w v : Fin d → ℝ) (δ ε : ℝ)
    {R T W : Matrix (Fin 2) (Fin 2) ℝ} {e : ℝ}
    (h : CrossRay 1 1 R 2) (g : CrossRay 1 1 T 2)
    (hu : ∀ i j, |R i j| ≤ |W i j|) (hv : ∀ i j, |T i j| ≤ |W i j|)
    (hz : 0 ≤ e) (hd : ∀ i j, |R i j - T i j| ≤ e) :
    let E := weightedGramEvent w δ (0 : Fin 2) 1
    let F := weightedGramEvent v ε (0 : Fin 2) 1
    let f := fun A ↦ pairedEventCov 1 1 A E F
    |f R - f T - ∑ k, (f (crossPiece R k) - f (crossPiece T k))| ≤
      insertionConstant 2⁻¹ * (4 * e) * crossInteraction W := by
  intro E F f
  have := centeredArrayLaw_probability (Fin d) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  simpa only [mul_one] using identityInteraction_change h g (by norm_num) hu hv hz hd
    (measurableSet_weightedGramEvent w δ (0 : Fin 2) 1)
    (measurableSet_weightedGramEvent v ε (0 : Fin 2) 1)
    (rowSignInvariant_weightedGramEvent _ _ _ _) (rowSignInvariant_weightedGramEvent _ _ _ _)
    measureReal_le_one measureReal_le_one
