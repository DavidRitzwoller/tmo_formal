/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.Covariance.AuxiliaryScales
import Mathlib.Tactic.Positivity

/-!
# Relative scale of the two auxiliary covariance blocks

Both the Gaussian bias comparison and the empirical quartile argument
use the change in squared Frobenius norm caused by the Schur correction.
-/

@[expose] public section
open ELU Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- The squared auxiliary scale ratio, before including the pair factor. -/
noncomputable def Model.squaredRatio : ℝ := (∑ j, M.θ j ^ 2) / M.blockSq

/-- The constant in the relative Frobenius error bound. -/
noncomputable def Bounds.blockError (b : Bounds) : ℝ := (2 * b.C ^ 3 + b.C ^ 4) / b.c ^ 2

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

end TMO
