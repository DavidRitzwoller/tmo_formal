/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalMean.ConditionalMeanMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Common rate for the conditional selection variance

This is the factor in parentheses in the bound for the repeated
indices. The logarithm squared is absorbed by the first term.
-/

@[expose] public section
open ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {η : ℝ}

noncomputable def Model.conditionalRate (η : ℝ) : ℝ :=
  M.V ^ η + s * √d / n + d * M.V ^ (1 + η) * log M.V⁻¹

theorem Model.rate_ge_floor (h : VarianceRegime M) (η : ℝ) :
    M.V ^ η ≤ M.conditionalRate η := by
  have hv := M.target_pos
  have hl := zero_le_one.trans h.log
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ s * √d / n)).trans
    (le_add_of_nonneg_right (by positivity))

theorem Model.rate_ge_sparse (h : VarianceRegime M) (η : ℝ) :
    s * √d / n ≤ M.conditionalRate η := by
  have hv := M.target_pos
  have hl := zero_le_one.trans h.log
  exact (le_add_of_nonneg_left (by positivity : 0 ≤ M.V ^ η)).trans
    (le_add_of_nonneg_right (by positivity))

theorem Model.conditionalRate_pos (h : VarianceRegime M) (η : ℝ) :
    0 < M.conditionalRate η :=
  (Real.rpow_pos_of_pos M.target_pos _).trans_le (M.rate_ge_floor h η)

theorem Model.inv_n_target : 1 / (n : ℝ) ≤ M.V / b.c := by
  rw [le_div_iff₀ b.lower, one_div, inv_mul_eq_div]
  exact M.target_bounds.1

theorem Model.log_square_weight (h : VarianceRegime M) : M.V * log M.V⁻¹ ^ 2 ≤ 2 := by
  have hv := M.target_pos
  have ht := Real.pow_div_factorial_le_exp _ (zero_le_one.trans h.log) 2
  rw [Real.exp_log (inv_pos.mpr hv)] at ht
  norm_num [Nat.factorial] at ht
  rw [← one_div, le_div_iff₀ hv] at ht
  rw [log_inv, neg_sq]
  linarith only [ht]

theorem Model.conditional_level (h : VarianceRegime M) (η : ℝ) (m : ℕ) :
    M.V * M.V ^ η * quadraticLevel (d * m) (log M.V⁻¹) ^ 2 ≤
      (2 * m + 4 : ℝ) * M.conditionalRate η := by
  have hv := M.target_pos
  have hl := zero_le_one.trans h.log
  have he := (quadraticLevel_sq (d * m) hl).2
  rw [Nat.cast_mul] at he
  have hx := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ M.V * M.V ^ η)
  have hy := mul_le_mul_of_nonneg_left (M.log_square_weight h) (by positivity : 0 ≤ M.V ^ η)
  have hh : d * M.V ^ (1 + η) * log M.V⁻¹ ≤ M.conditionalRate η :=
    le_add_of_nonneg_left (by positivity)
  have ht := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m)
  rw [Real.rpow_add hv, Real.rpow_one] at ht
  linarith only [hx,hy,ht,M.rate_ge_floor h η]

end TMO
