/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.Residualization.ScaleCancellation
public import ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramPerturbation
import ELU.Algebra.Projections.ProjectionBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbing the pair parameters in the feasible screening probability

The coordinate change from scale and correlation to scale and covariance
uses the same two diagonal variances as in the likelihood calculation.
-/

@[expose] public section
open MeasureTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Uniform entry error due to centering the spatial covariance. -/
noncomputable def Model.D : ℝ := (2 * b.C + 1) * M.V

theorem Model.D_pos : 0 < M.D := by
  have := b.upper
  have := M.target_pos
  unfold D
  positivity

theorem Model.beta_bound (hd : 1 ≤ d) (δ : ℝ) : |M.β δ| ≤ 32 * √d :=
  gaussianGramTail_scale_bound M.θ δ hd

/-- Part (i) of the signed feasible-selection calculation. -/
theorem Model.scale_contribution (hd : 1 ≤ d) (hv : M.smallCentering) (δ : ℝ) :
    |M.β δ * M.nullScale| ≤ 32 * b.nullScaleConstant * ((s : ℝ) / n * M.V * √d) :=
  M.nullScale_term hv δ (M.beta_bound hd δ)

theorem Model.oracle_scale_close (hv : M.smallCentering) (i k : Fin n) :
    |ψ M.centeredCov i k - 1| ≤ M.D :=
  geometric_mean_close hv (M.diagonal_error i) (M.diagonal_error k)

theorem Model.projected_error (i k : Fin n) (Y : Data n d) :
    |M.projectedCov (primary Y) i k - M.units.mat i k| ≤ M.D + M.R i k Y := by
  refine (abs_sub_le _ (M.centeredCov i k) _).trans ?_
  rw [add_comm M.D]
  exact add_le_add (M.R_bounds i k Y).2.2 (M.centered_error i k)

theorem Model.projected_diagonal (i k : Fin n) (Y : Data n d) :
    |M.projectedCov (primary Y) i i - 1| ≤ M.D + M.R i k Y ∧
    |M.projectedCov (primary Y) k k - 1| ≤ M.D + M.R i k Y := by
  rw [add_comm M.D]
  obtain ⟨hi,hk,-⟩ := M.R_bounds i k Y
  exact ⟨(abs_sub_le _ (M.centeredCov i i) _).trans (add_le_add hi (M.diagonal_error i)),
    (abs_sub_le _ (M.centeredCov k k) _).trans (add_le_add hk (M.diagonal_error k))⟩

theorem Model.feasible_scale_close (i k : Fin n) (Y : Data n d)
    (h : M.D + M.R i k Y ≤ 1 / 2) :
    |ψ (M.projectedCov (primary Y)) i k - 1| ≤ M.D + M.R i k Y :=
  geometric_mean_close h (M.projected_diagonal i k Y).1 (M.projected_diagonal i k Y).2

theorem Model.scale_change (hv : M.D ≤ 1 / 4) (i k : Fin n) (Y : Data n d)
    (hr : M.R i k Y ≤ 1 / 4) : |M.Δψ i k Y| ≤ 5 * M.R i k Y := by
  have hd : M.smallCentering := show M.D ≤ 1 / 2 by linarith
  have hm := M.scale_remainder hd i k Y
  have hr0 := M.R_nonneg i k Y
  change _ ≤ 8 * M.D * _ + _ at hm
  have hl := abs_sub_le (M.Δψ i k Y) (M.linearScale i k Y) 0
  rw [sub_zero, sub_zero] at hl
  nlinarith only [hl, hm, M.linearScale_bound i k Y, mul_le_mul_of_nonneg_right hv hr0,
    mul_le_mul_of_nonneg_right hr hr0]

end TMO
