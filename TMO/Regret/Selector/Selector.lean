/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.Grid.RegretGrid
public import ELU.Statistics.Decision.WeightedRMS
public import ELU.Statistics.Covariance.SampleCovariance
public import ELU.Statistics.Selection.MeasurableOptimizer

/-!
# The feasible regularized selector

The auxiliary index j corresponds to outcome j.succ. Each estimate
uses the same Section 4 rule after moving its primary outcome out of
the auxiliary bank. The thresholds here are the known true endpoints.
-/

@[expose] public section
open ELU MeasureTheory Real
namespace TMO
variable {b : Bounds} {n d s g : ℕ} (M : Model b n d s)

/-- Denominator of the j-th summand in `eq: xi def`. -/
noncomputable def penaltyWeight (Y : Data n d) (j : Fin d) : ℝ :=
  1 - sampleCorrelation (Y 0) (Y j.succ) ^ 2

/-- Nonnegative root of the weighted mean squared contrasts. -/
noncomputable def penalty (Y : Data n d) (δ : ℝ) : ℝ :=
  weightedRMS (penaltyWeight Y) fun j ↦ estimate Y j.succ δ - estimate Y 0 δ

noncomputable def Model.score (G : Grid g) (Y : Data n d) (k : Fin g) : ℝ :=
  estimate Y 0 (M.thresholdAt G k) - penalty Y (M.thresholdAt G k)

/-- Greatest maximizer in `eq: hat k`. -/
noncomputable def Model.selector (G : Grid g) (Y : Data n d) : Fin g :=
  letI := G.nonzero
  lastMax (M.score G Y)

/-- Greatest minimizer in `eq: true bias and optimizer`. -/
noncomputable def Model.biasOracle (G : Grid g) : Fin g :=
  letI := G.nonzero
  lastMin fun k ↦ |M.gridBias G k|

noncomputable def Model.riskOracle (G : Grid g) : Fin g :=
  letI := G.nonzero
  lastMin (M.gridRisk G)

/-- The exponent in both regret conclusions uses the bias optimizer. -/
noncomputable def Model.regretBound (G : Grid g) : ℝ :=
  M.V ^ (G.η (M.biasOracle G) / 2) + M.regretRate

theorem measurable_penaltyWeight (j : Fin d) :
    Measurable (fun Y : Data n d ↦ penaltyWeight Y j) :=
  measurable_const.sub ((measurable_sampleCorrelation
    (measurable_pi_apply 0) (measurable_pi_apply j.succ)).pow_const 2)

theorem measurable_penalty (δ : ℝ) : Measurable (fun Y : Data n d ↦ penalty Y δ) := by
  apply Measurable.sqrt
  unfold sampleMean
  refine (Finset.measurable_fun_sum _ fun j _ ↦ ?_).div_const _
  exact (((measurable_estimate j.succ δ).sub
    (measurable_estimate 0 δ)).pow_const 2).div (measurable_penaltyWeight j)

theorem Model.measurable_selector (G : Grid g) : Measurable (M.selector G) := by
  let := G.nonzero
  exact measurable_lastMax (f := M.score G) fun k ↦
    (measurable_estimate 0 _).sub (measurable_penalty _)

theorem Model.selector_eq_iff (G : Grid g) (Y : Data n d) (k : Fin g) :
    M.selector G Y = k ↔ (∀ j, M.score G Y j ≤ M.score G Y k) ∧
      ∀ j, k < j → M.score G Y j < M.score G Y k := by
  let := G.nonzero
  exact lastMax_eq_iff _ _

theorem Model.biasOracle_eq_iff (G : Grid g) (k : Fin g) :
    M.biasOracle G = k ↔ (∀ j, |M.gridBias G k| ≤ |M.gridBias G j|) ∧
      ∀ j, k < j → |M.gridBias G k| < |M.gridBias G j| := by
  let := G.nonzero
  exact lastMin_eq_iff (fun j ↦ |M.gridBias G j|) k

theorem Model.minimum_gridRisk (G : Grid g) :
    IsLeast (Set.range (M.gridRisk G)) (M.gridRisk G (M.riskOracle G)) := by
  let := G.nonzero
  refine ⟨Set.mem_range_self _, ?_⟩
  rintro _ ⟨k,rfl⟩
  exact lastMin_value_le (M.gridRisk G) k

end TMO
