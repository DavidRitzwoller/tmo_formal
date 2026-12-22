/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.ConditionalVarianceExpansion
public import TMO.Variance.ConditionalVariance.CenteredSelectionComparison
public import TMO.Variance.PopulationOracle.PopulationSupport
public import TMO.Bias.Decomposition.BiasComponents
public import ELU.Probability.Gaussian.Moments.GaussianFourthSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The centered oracle contribution to expected conditional variance

Part (i) of `lem: weighted product screening covariance bounds`.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Real Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η δ : ℝ} (M : Model b n d s)

noncomputable def Bounds.centeringConstant (b : Bounds) : ℝ :=
  3 * (3 * b.C + 1) ^ 2 * (18 / b.c) * (2 * b.C + 1) * b.C

theorem Bounds.centeringConstant_nonneg (b : Bounds) : 0 ≤ b.centeringConstant := by
  have := b.lower
  have := b.upper
  unfold centeringConstant
  positivity

/-- Use all three Wick pairings, including those with repeated labels. -/
theorem Model.fixed_centering_change (h : VarianceRegime M) (δ : ℝ) :
    |M.fixedContribution M.centeredCov δ - M.fixedContribution M.units.mat δ| ≤
      b.centeringConstant * M.V ^ 2 * (s * √d / n) := by
  have hn := M.n_pos
  have hc := b.lower
  have hC := b.upper
  have hp := M.D_pos
  have ht := M.primary_vector.fourth_weighted_sum M.centered_row_abs
    (by positivity : 0 ≤ 18 / b.c * √d * M.D)
    (fun i j k l ↦ M.Ψ M.centeredCov δ i j k l - M.Ψ M.units.mat δ i j k l)
    (M.centered_Ψ_comparison h δ)
  rw [Fintype.card_fin] at ht
  unfold fixedContribution
  rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 4)]
  simp only [← sum_sub_distrib, ← mul_sub]
  refine (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ (n : ℝ) ^ 4)).trans ?_
  let K := 3 * (3 * b.C + 1) ^ 2 * (18 / b.c) * (2 * b.C + 1) * M.V ^ 2
  calc
    _ = K * (M.V * √d) := by
      unfold K D
      field_simp
    _ ≤ K * (b.C * (s * √d / n)) :=
      mul_le_mul_of_nonneg_left M.target_mul_sqrt_le (by unfold K; positivity)
    _ = _ := by unfold K Bounds.centeringConstant; ring

noncomputable def Bounds.centeredConstant (b : Bounds) : ℝ :=
  b.populationConstant + b.centeringConstant

theorem Bounds.centeredConstant_nonneg (b : Bounds) : 0 ≤ b.centeredConstant :=
  add_nonneg b.populationConstant_nonneg b.centeringConstant_nonneg

/-- Display `eq: centered oracle conditional variance bound`. -/
theorem Model.fixed_centered_bound (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    M.fixedContribution M.centeredCov δ ≤ b.centeredConstant * M.V ^ 2 *
      ((((s : ℝ) + 1) / n) + M.V ^ η + s * √d / n) := by
  have hv := M.target_pos
  have hp := (M.fixed_population_le δ).trans
    (M.population_variance_bound h.toCorrectionRegime h1 hδ)
  have hc := (le_abs_self _).trans (M.fixed_centering_change h δ)
  have ha := b.centeringConstant_nonneg
  have hb := b.populationConstant_nonneg
  have h2 : 0 ≤ b.centeringConstant * M.V ^ 2 * ((((s : ℝ) + 1) / n) + M.V ^ η) := by
    positivity
  have h3 : 0 ≤ b.populationConstant * M.V ^ 2 * (s * √d / n) := by positivity
  unfold Bounds.centeredConstant
  linarith only [hp,hc,h2,h3]

end TMO
