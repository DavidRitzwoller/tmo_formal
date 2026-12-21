/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import TMO.OracleScales
public import ELU.Probability.CovarianceEntries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing the two Gaussian laws for the oracle probability

Follow the trace comparison, the difference of squares in the pair
factor and the product expansion of the relative variance.
-/

@[expose] public section
open ELU Finset Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Unit diagonal and positive semidefiniteness bound every correlation. -/
theorem Correlation.abs_le (A : Correlation b n) (i k : Fin n) :
    |A.mat i k| ≤ 1 := by
  have h := covariance_abs_le_diagonal_avg A.psd i k
  rw [A.diagonal, A.diagonal] at h
  exact h.trans_eq (by norm_num)

/-- Away from the diagonal, uniform conditioning separates the correlations
from both endpoints. -/
theorem Correlation.abs_le_off (A : Correlation b n) {i k : Fin n} (hi : i ≠ k) :
    |A.mat i k| ≤ 1 - b.c := by
  have h := covariance_abs_le_of_lower A.psd.1 A.lower hi
  rw [A.diagonal, A.diagonal] at h
  exact h.trans_eq (by ring)

/-- Comparison of the mean in `eq: oracle normal mean comparison`. -/
theorem Model.oracleMean_error (hd : 0 < d) (i k : Fin n) :
    |M.oracleMean i k - M.units.mat i k| ≤ (2 * b.C + 1) * M.V + b.C ^ 2 / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let w := (∑ j, M.θ j) / d
  have hw : 0 ≤ w := div_nonneg
    (sum_nonneg fun j _ ↦ b.lower.le.trans (M.θ_bounds j).1) hd'.le
  have ht : w ≤ 1 := by
    unfold w
    rw [div_le_iff₀ hd', M.θ_trace, one_mul]
    exact sub_le_self _ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hl : |w - 1| ≤ b.C ^ 2 / d := by
    unfold w
    rw [div_sub_one hd'.ne', M.θ_trace, sub_right_comm, sub_self, zero_sub, abs_div,
      abs_neg, abs_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _), abs_of_pos hd']
    exact div_le_div_of_nonneg_right M.outcome_row_bound hd'.le
  change |w * M.centeredCov i k - M.units.mat i k| ≤ _
  rw [show w * M.centeredCov i k - M.units.mat i k =
    w * (M.centeredCov i k - M.units.mat i k) + (w - 1) * M.units.mat i k by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hw]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ht).trans (M.centered_error i k))
    ((mul_le_of_le_one_right (abs_nonneg _) (M.units.abs_le i k)).trans hl)

/-- Pairwise comparison from `eq: oracle normal variance factor comparison`. -/
theorem Model.pairFactor_bounds (hv : M.smallCentering) (i k : Fin n) :
    1 / 8 ≤ M.pairFactor i k ∧ M.pairFactor i k ≤ 8 ∧
      |M.pairFactor i k - 1| ≤ 6 * ((2 * b.C + 1) * M.V) := by
  have he (j : Fin n) : |M.centeredCov j j - 1| ≤ (2 * b.C + 1) * M.V := by
    simpa only [M.units.diagonal] using M.centered_error j j
  exact product_variance_factor_ratio (M.units.abs_le i k) (he i) (he k)
    (M.centered_error i k) hv

/-- Compact lower endpoint for the interval joining the variance ratio to one. -/
noncomputable def Bounds.ratioFloor (b : Bounds) : ℝ := min 1 (b.c ^ 2 / b.C ^ 2 * (1 / 8))

theorem Bounds.ratioFloor_pos (b : Bounds) : 0 < b.ratioFloor := by
  have := b.upper
  have := b.lower
  unfold ratioFloor
  positivity

theorem Model.oracleVar_ratio_lower (hd : 0 < d) (hv : M.smallCentering) (i k : Fin n) :
    b.ratioFloor ≤ M.oracleVar i k / M.pairVar i k := by
  rw [M.oracleVar_ratio hd]
  have hl := (M.squaredRatio_bounds hd).1
  exact (min_le_right _ _).trans
    (mul_le_mul hl (M.pairFactor_bounds hv i k).1 (by norm_num) (le_trans (by positivity) hl))

/-- Relative variance error with distinct terms for the two covariance factors. -/
theorem Model.oracleVar_ratio_error (hd : 0 < d) (hv : M.smallCentering) (i k : Fin n) :
    |M.oracleVar i k / M.pairVar i k - 1| ≤
      b.blockError / d * 8 + 6 * ((2 * b.C + 1) * M.V) := by
  obtain ⟨hl, hu, he⟩ := M.pairFactor_bounds hv i k
  rw [M.oracleVar_ratio hd, show M.squaredRatio * M.pairFactor i k - 1 =
    (M.squaredRatio - 1) * M.pairFactor i k + (M.pairFactor i k - 1) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ he)
  rw [abs_mul, abs_of_pos (show 0 < M.pairFactor i k by linarith only [hl])]
  exact mul_le_mul (M.squaredRatio_error hd) hu (by linarith only [hl])
    ((abs_nonneg _).trans (M.squaredRatio_error hd))

end TMO
