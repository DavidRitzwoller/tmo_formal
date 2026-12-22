/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.ConditionalVarianceBound
public import TMO.Variance.ConditionalMean.ConditionalMeanBound
public import TMO.Model.Risk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalizing the three components of Lemma 4.3

The comparison of rates uses the two smallness bounds separately.
Both follow eventually from the displayed hypothesis of Lemma 4.2.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {η δ : ℝ}

theorem Model.sqrt_floor (η : ℝ) : √(M.V ^ η) = M.V ^ (η / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul M.target_pos.le]
  congr 1
  ring

theorem Model.riskRate_nonneg (η : ℝ) : 0 ≤ M.riskRate η := by
  have := M.target_pos
  unfold riskRate
  positivity

/-- Display `eq: normalized oracle variance bound`. -/
theorem Model.normalized_population (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    √(Var[M.populationEstimate δ; M.P]) / M.V ≤
      √(2 * b.populationConstant) * (√(s * √d / n) + M.V ^ (η / 2)) := by
  have hv := M.target_pos
  have hc := b.populationConstant_nonneg
  have ht : ((s : ℝ) + 1) / n + M.V ^ η ≤
      2 * (√(s * √d / n) + M.V ^ (η / 2)) ^ 2 := by
    rw [← M.sqrt_floor η, add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith only [M.support_fraction h, Real.rpow_nonneg hv.le η,
      mul_nonneg (Real.sqrt_nonneg (s * √d / n)) (Real.sqrt_nonneg (M.V ^ η))]
  rw [div_le_iff₀ hv, Real.sqrt_le_left (by positivity)]
  refine (M.population_variance_bound h.toCorrectionRegime h1 hδ).trans
    ((mul_le_mul_of_nonneg_left ht (mul_nonneg hc (sq_nonneg _))).trans_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Display `eq: variance logarithmic square absorption` followed by
the comparison in `eq: normalized conditional mean difference bound`. -/
theorem Model.conditional_mean_rate (h : VarianceRegime M) (h0 : 0 ≤ η)
    (hd : d * M.V ^ (1 + η) * log M.V⁻¹ ≤ 1) (hs : s * √d / n ≤ 1) :
    1 / √d + s * √d / n + M.V ^ (1 + η) * (d * log M.V⁻¹ + log M.V⁻¹ ^ 2) ≤
      2 * M.riskRate η := by
  have hv := M.target_pos
  have he := mul_le_mul_of_nonneg_left (M.log_square_weight h) (Real.rpow_nonneg hv.le η)
  have ht : M.V ^ η ≤ M.V ^ (η / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hv h.smallTarget (by linarith)
  have ha := Real.le_sqrt_self_iff.mpr hd
  have hb := Real.le_sqrt_self_iff.mpr hs
  unfold riskRate
  rw [Real.rpow_add hv, Real.rpow_one] at ha ⊢
  linarith only [he, ht, ha, hb, show 0 ≤ 1 / √d by positivity,
    Real.sqrt_nonneg (s * √d / n), Real.sqrt_nonneg (d * (M.V * M.V ^ η) * log M.V⁻¹)]

theorem Model.sqrt_conditional_rate (h : VarianceRegime M) (η : ℝ) :
    √(M.conditionalRate η) ≤
      M.V ^ (η / 2) + √(s * √d / n) + √(d * M.V ^ (1 + η) * log M.V⁻¹) := by
  have hv := M.target_pos
  have hl := zero_le_one.trans h.log
  rw [← M.sqrt_floor η, Real.sqrt_le_left (by positivity), conditionalRate, add_sq,
    add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  linarith only [mul_nonneg (Real.sqrt_nonneg (M.V ^ η)) (Real.sqrt_nonneg (s * √d / n)),
    mul_nonneg (add_nonneg (Real.sqrt_nonneg (M.V ^ η)) (Real.sqrt_nonneg (s * √d / n)))
      (Real.sqrt_nonneg (d * M.V ^ (1 + η) * log M.V⁻¹))]

/-- Display `eq: normalized conditional covariance bound`. -/
theorem Model.normalized_conditional (h : VarianceRegime M) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    √(M.meanCondVar δ) / M.V ≤ √b.conditionalVarianceConstant *
      (M.V ^ (η / 2) + √(s * √d / n) + √(d * M.V ^ (1 + η) * log M.V⁻¹)) := by
  have hc := b.conditionalVarianceConstant_nonneg
  rw [div_le_iff₀ M.target_pos]
  refine (Real.sqrt_le_sqrt (M.meanCondVar_bound h h0 h1 hδ)).trans ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hc, Real.sqrt_sq M.target_pos.le]
  exact (mul_le_mul_of_nonneg_left (M.sqrt_conditional_rate h η)
    (mul_nonneg (Real.sqrt_nonneg _) M.target_pos.le)).trans_eq (by ring)

end TMO
