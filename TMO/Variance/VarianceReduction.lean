/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.PopulationOracle.PopulationScreening
public import ELU.Probability.Conditional.VarianceComponents

/-!
# The standard deviation reduction for Lemma 4.3
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Expected conditional variance given the centered primary column. -/
noncomputable def Model.meanCondVar (δ : ℝ) : ℝ :=
  M.P[Var[fun Y ↦ estimate Y 0 δ; M.P | primaryInfo n d]]

theorem Model.meanCondVar_nonneg (δ : ℝ) : 0 ≤ M.meanCondVar δ :=
  mean_condVar_nonneg (primaryInfo_le n d) _

/-- Exact total variance identity for feasible screening. -/
theorem Model.total_variance (δ : ℝ) :
    M.meanCondVar δ + Var[M.feasibleMean δ; M.P] =
      Var[fun Y ↦ estimate Y 0 δ; M.P] :=
  integral_condVar_add_variance_condExp (primaryInfo_le n d) (M.memLp_estimate 0 δ)

/-- The three terms in `eq: variance component reduction`. -/
theorem Model.variance_reduction (δ : ℝ) :
    √(Var[fun Y ↦ estimate Y 0 δ; M.P]) ≤
      √(Var[M.populationEstimate δ; M.P]) +
      lpNorm (M.feasibleMean δ - M.populationMean δ) 2 M.P + √(M.meanCondVar δ) :=
  sqrt_variance_components (primaryInfo_le n d)
    (M.memLp_estimate 0 δ) (M.memLp_populationEstimate δ)

end TMO
