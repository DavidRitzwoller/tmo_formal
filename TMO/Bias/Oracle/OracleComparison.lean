/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.Covariance.OracleParameters
public import ELU.Probability.Gaussian.Arrays.GaussianLocationScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oracle normal tail stability

Use the location and logarithmic scale comparison in
`eq: gaussian location scale comparison`. Both bounds hold uniformly
over all ordered pairs and all real thresholds.
-/

@[expose] public section
open ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

noncomputable def Bounds.locationError (b : Bounds) : ℝ :=
  2 / b.c * ((2 * b.C + 1) + b.C ^ 2)

noncomputable def Bounds.scaleError (b : Bounds) : ℝ :=
  (2 * b.ratioFloor)⁻¹ * (8 * b.blockError + 6 * (2 * b.C + 1))

theorem Model.oracleVar_pos (hd : 0 < d) (hv : M.smallCentering) (i k : Fin n) :
    0 < M.oracleVar i k := by
  have := b.lower
  exact lt_of_lt_of_le (by positivity) (M.oracleVar_lower hd hv i k)

/-- The mean difference is measured in units of the oracle standard deviation. -/
theorem Model.oracle_location (hd : 0 < d) (hv : M.smallCentering) (i k : Fin n) :
    |M.oracleMean i k - M.units.mat i k| / √(M.oracleVar i k) ≤
      b.locationError * (1 / √d + M.V * √d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc := b.lower
  have hC := b.upper
  have hp := M.target_pos
  have hr : √d / d = 1 / √d := by
    rw [div_eq_div_iff (by positivity) (by positivity), ← sq, sq_sqrt hd'.le, one_mul]
  refine (div_le_div₀ (by positivity) (M.oracleMean_error hd i k) (by positivity)
    (le_sqrt_of_sq_le (M.oracleVar_lower hd hv i k))).trans ?_
  calc
    _ = 2 / b.c * ((2 * b.C + 1) * (M.V * √d) + b.C ^ 2 * (√d / d)) := by
      rw [div_div_eq_mul_div]
      ring
    _ ≤ _ := by
      rw [hr, Bounds.locationError, mul_assoc (2 / b.c)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_mul (2 * b.C + 1) (b.C ^ 2)]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
        (by positivity)) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (by positivity))

/-- Mean value bound for the logarithm on the interval between the
relative variance and one. -/
theorem Model.oracle_log_scale (hd : 0 < d) (hv : M.smallCentering) (i k : Fin n) :
    |log (√(M.oracleVar i k) / √(M.pairVar i k))| ≤
      b.scaleError * (1 / √d + M.V * √d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs := one_le_sqrt.mpr hd'
  have hp := M.target_pos
  have hC := b.upper
  have hb : 0 ≤ b.blockError := by
    unfold Bounds.blockError
    positivity
  have ht := abs_log_sqrt_ratio_le (M.oracleVar_pos hd hv i k) (M.pairVar_pos hd i k)
    b.ratioFloor_pos (min_le_left _ _) (M.oracleVar_ratio_lower hd hv i k)
  refine ht.trans ?_
  rw [Bounds.scaleError, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (mul_nonneg (by norm_num)
    b.ratioFloor_pos.le))
  refine (M.oracleVar_ratio_error hd hv i k).trans ?_
  have hx : 1 / (d : ℝ) ≤ 1 / √d + M.V * √d :=
    (one_div_le_one_div_of_le (by positivity) (sqrt_le_self_iff.mpr (Or.inr hd'))).trans
      (le_add_of_nonneg_right (by positivity))
  have hy : M.V ≤ 1 / √d + M.V * √d :=
    (le_mul_of_one_le_right hp.le hs).trans (le_add_of_nonneg_left (by positivity))
  rw [add_mul (8 * b.blockError)]
  refine add_le_add ((show b.blockError / d * 8 = 8 * b.blockError * (1 / d) by ring).le.trans
    (mul_le_mul_of_nonneg_left hx (by positivity))) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hy (by positivity)

/-- Both Gaussian tails in `eq: oracle tail stability cdf comparison`. -/
theorem Model.oracle_gaussian_comparison (hd : 0 < d) (hv : M.smallCentering)
    (i k : Fin n) (δ : ℝ) :
    |gaussianTail δ (M.oracleMean i k) (M.oracleVar i k) -
      gaussianTail δ (M.units.mat i k) (M.pairVar i k)| ≤
        2 * (b.locationError + b.scaleError) * (1 / √d + M.V * √d) := by
  refine (gaussian_tail_location_scale δ _ _ (M.oracleVar_pos hd hv i k)
    (M.pairVar_pos hd i k)).trans ?_
  rw [mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (M.oracle_location hd hv i k) (M.oracle_log_scale hd hv i k)) (by norm_num)

end TMO
