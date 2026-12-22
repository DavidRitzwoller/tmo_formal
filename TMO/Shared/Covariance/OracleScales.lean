/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.GaussianRepresentation.OracleRotation
public import TMO.Shared.Covariance.BlockScale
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
