/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.Covariance.CenteredBounds
public import ELU.Probability.Gaussian.Moments.ResidualMoment
public import ELU.Algebra.Projections.CenteringSupport
public import ELU.Probability.Gaussian.Moments.GaussianProductNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moments of the feasible covariance perturbation

For `lem: projection residualization bounds`, use the covariance square
root and the even moments on the centered sphere. The two coordinate
bounds and the expansion into three terms are in ELU P50–P52.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Matrix Finset Real
open scoped Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Centered primary vector on the original data space. -/
theorem Model.primary_vector : GaussianVector M.P primary M.centeredCov :=
  M.centered_array.column 0 (M.outcomes.diagonal 0)

/-- A diagonal bound without a smallness restriction. -/
theorem Model.centered_diag_uniform (i : Fin n) : M.centeredCov i i ≤ b.C ^ 2 := by
  have h := M.centered_upper (Pi.single i 1)
  have hl : M.centeredCov i i ≤ b.C * (n * M.V) := by
    have hh := (le_abs_self _).trans h
    simpa [single_dotProduct, Pi.single_apply, ite_pow] using hh
  have hu := (le_div_iff₀ M.n_pos).mp M.target_bounds.2
  rw [mul_comm] at hu
  rw [sq]
  exact hl.trans (mul_le_mul_of_nonneg_left hu b.upper.le)

/-- Second moment norm of each primary pair, repeated indices allowed. -/
theorem Model.primary_product_norm (i k : Fin n) :
    lpNorm (fun Y ↦ primary Y i * primary Y k) 2 M.P ≤ √3 * b.C ^ 2 :=
  M.primary_vector.product_norm M.centered_diag_uniform i k

/-- Entrywise difference in `eq: feasible covariance perturbation`. -/
noncomputable def Model.entryChange (i k : Fin n) (Y : Data n d) : ℝ :=
  M.projectedCov (primary Y) i k - M.centeredCov i k

/-- One coefficient valid for all dimensions, orders and indices. -/
noncomputable def Bounds.momentConstant (b : Bounds) : ℝ := 24 * b.C ^ 3 / b.c

theorem Bounds.momentConstant_pos (b : Bounds) : 0 < b.momentConstant := by
  have := b.upper
  have := b.lower
  unfold momentConstant
  positivity

/-- The estimate `eq: feasible projection higher moments` at every
positive integer order index, with no restriction on the coordinate pair. -/
theorem Model.projection_moments (i k : Fin n) {m : ℕ} (hm : 0 < m) :
    AllMoments M.P (M.entryChange i k) ∧
      lpNorm (M.entryChange i k) (2 * m) M.P ≤ b.momentConstant * m * M.V := by
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast M.three_le
  have hn' : 0 < n := by exact_mod_cast M.n_pos
  have ht := centering_trace_of_pos hn'
  have hp : 0 < ∑ j, centeringMatrix n j j := ht.symm ▸ (by linarith : 0 < (n : ℝ) - 1)
  have hh := M.primary_vector.residual_moment M.centered_psd M.centered_row_sum
    (centering_transpose n) (centering_mul_self n) hp (centered_mul_centering M.units.mat)
    b.lower (centered_quadratic_lower M.units.lower) (mul_pos b.upper M.unitScale_pos).le
    M.centered_eigenvalue_le M.centered_upper M.centered_diag_uniform i k hm
  refine ⟨hh.1, hh.2.trans ?_⟩
  rw [ht, Bounds.momentConstant]
  have hc := b.lower
  have hC := b.upper
  have hv := M.target_pos
  have hn2 : 0 < (n : ℝ) - 1 := by linarith
  field_simp
  linarith

theorem Model.allMoments_entryChange (i k : Fin n) : AllMoments M.P (M.entryChange i k) :=
  (M.projection_moments i k (m := 1) one_pos).1

end TMO
