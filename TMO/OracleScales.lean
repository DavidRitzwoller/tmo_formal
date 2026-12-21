/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import TMO.OracleRotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary and pairwise scales for the oracle approximation

The residual and principal auxiliary blocks use different Frobenius
norms. Keep their ratio separate from the factor depending on the two
coordinates of the centered spatial covariance.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Finset Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- The squared auxiliary scale ratio, before including the pair factor. -/
noncomputable def Model.squaredRatio : ℝ := (∑ j, M.θ j ^ 2) / M.blockSq

/-- The constant in the relative Frobenius error bound. -/
noncomputable def Bounds.blockError (b : Bounds) : ℝ := (2 * b.C ^ 3 + b.C ^ 4) / b.c ^ 2

/-- Relative variance change from the spatial entries alone. -/
noncomputable def Model.pairFactor (i k : Fin n) : ℝ :=
  (M.centeredCov i i * M.centeredCov k k + M.centeredCov i k ^ 2) /
    (1 + M.units.mat i k ^ 2)

/-- Reference variance in the Gaussian comparison for a given pair. -/
noncomputable def Model.pairVar (i k : Fin n) : ℝ :=
  M.v₀ * (1 + M.units.mat i k ^ 2)

theorem Model.pairVar_pos (hd : 0 < d) (i k : Fin n) : 0 < M.pairVar i k := by
  have h0 := M.v₀_pos hd
  unfold pairVar
  positivity

/-- Relative variance identity in `eq: oracle normal variance comparison`. -/
theorem Model.oracleVar_ratio (hd : 0 < d) (i k : Fin n) :
    M.oracleVar i k / M.pairVar i k = M.squaredRatio * M.pairFactor i k := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he : M.v₀ = M.blockSq / (d : ℝ) ^ 2 := rfl
  rw [oracleVar, pairVar, he, squaredRatio, pairFactor, mul_div_mul_comm,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hd'.ne')]

/-- The auxiliary squared norm ratio is bounded above and away from zero. -/
theorem Model.squaredRatio_bounds (hd : 0 < d) :
    b.c ^ 2 / b.C ^ 2 ≤ M.squaredRatio ∧ M.squaredRatio ≤ b.C ^ 2 / b.c ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc := b.lower
  have hC := b.upper
  have hp : 0 < (d : ℝ) * b.c ^ 2 := by positivity
  constructor
  · calc
      _ = (d * b.c ^ 2) / (d * b.C ^ 2) := (mul_div_mul_left _ _ hd'.ne').symm
      _ ≤ _ := div_le_div₀ (M.θ_sq_pos hd).le M.θ_sq_bounds.1
        (hp.trans_le M.blockSq_bounds.1) M.blockSq_bounds.2
  · calc
      _ ≤ (d * b.C ^ 2) / (d * b.c ^ 2) :=
        div_le_div₀ (by positivity) M.θ_sq_bounds.2 hp M.blockSq_bounds.1
      _ = _ := mul_div_mul_left _ _ hd'.ne'

theorem Model.squaredRatio_error (hd : 0 < d) :
    |M.squaredRatio - 1| ≤ b.blockError / d := by
  have hc := b.lower
  have hC := b.upper
  have hp : 0 < (d : ℝ) * b.c ^ 2 := by positivity
  have hb := hp.trans_le M.blockSq_bounds.1
  rw [squaredRatio, div_sub_one hb.ne', abs_div, abs_of_pos hb, Bounds.blockError,
    div_div, mul_comm (b.c ^ 2)]
  exact div_le_div₀ (by positivity) M.θ_sq_comparison hp M.blockSq_bounds.1

/-- The lower bound for the oracle standard deviation. -/
theorem Model.oracleVar_lower (hd : 0 < d) (hv : M.smallCentering) (i k : Fin n) :
    (b.c / (2 * √d)) ^ 2 ≤ M.oracleVar i k := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc := b.lower
  have hl := (M.centered_diag_bounds hv i).1
  have hk := (M.centered_diag_bounds hv k).1
  have hg := mul_le_mul hl hk (by norm_num) (by linarith)
  calc
    _ = (d * b.c ^ 2) / (d : ℝ) ^ 2 * (1 / 2 * (1 / 2)) := by
      rw [div_pow, mul_pow, sq_sqrt hd'.le]
      field_simp
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right M.θ_sq_bounds.1 (sq_nonneg _))
      (hg.trans (le_add_of_nonneg_right (sq_nonneg _))) (by norm_num)
      (div_nonneg (M.θ_sq_pos hd).le (sq_nonneg _))

end TMO
