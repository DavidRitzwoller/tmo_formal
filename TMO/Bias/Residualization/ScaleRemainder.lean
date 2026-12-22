/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.Residualization.FeasibleDecomposition
public import ELU.Analysis.Inequalities.GeometricMeanExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-order expansion of the scale on null pairs

This section proves `eq: feasible scale perturbation bound` using the
exact quadratic remainder in square roots. Use R to control both changes
in the diagonal. No lower bound is needed for the new diagonal entries.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

theorem Model.projected_psd (x : Fin n → ℝ) : (M.projectedCov x).PosSemidef := by
  unfold projectedCov
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact M.centered_psd.mul_mul_conjTranspose_same _

theorem Model.diagonal_error (i : Fin n) :
    |M.centeredCov i i - 1| ≤ (2 * b.C + 1) * M.V := by
  simpa only [M.units.diagonal] using M.centered_error i i

/-- Half the sum of the two diagonal changes. -/
noncomputable def Model.linearScale (i k : Fin n) (Y : Data n d) : ℝ :=
  (M.entryChange i i Y + M.entryChange k k Y) / 2

theorem Model.allMoments_linearScale (i k : Fin n) :
    AllMoments M.P (M.linearScale i k) :=
  ((M.allMoments_entryChange i i).add (M.allMoments_entryChange k k)).div_const _

theorem Model.linearScale_bound (i k : Fin n) (Y : Data n d) :
    |M.linearScale i k Y| ≤ M.R i k Y := by
  obtain ⟨hi, hk, -⟩ := M.R_bounds i k Y
  rw [linearScale, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hi, hk, abs_add_le (M.entryChange i i Y) (M.entryChange k k Y)]

theorem Model.scale_remainder (hv : M.smallCentering) (i k : Fin n) (Y : Data n d) :
    |M.Δψ i k Y - M.linearScale i k Y| ≤
      8 * ((2 * b.C + 1) * M.V) * M.R i k Y + 8 * M.R i k Y ^ 2 := by
  obtain ⟨hi, hk, -⟩ := M.R_bounds i k Y
  exact geometric_mean_remainder hv (M.diagonal_error i) (M.diagonal_error k)
    ((M.projected_psd _).diag_nonneg (i := i)) ((M.projected_psd _).diag_nonneg (i := k))
    hi hk

/-- Coefficients of the first two weighted moments of R. -/
noncomputable def Bounds.firstR (b : Bounds) : ℝ :=
  √3 * b.C ^ 2 * (3 * b.momentConstant)

noncomputable def Bounds.secondR (b : Bounds) : ℝ :=
  √3 * b.C ^ 2 * (6 * b.momentConstant) ^ 2

noncomputable def Bounds.scaleRemainderConstant (b : Bounds) : ℝ :=
  8 * (2 * b.C + 1) * b.firstR + 8 * b.secondR

theorem Bounds.firstR_nonneg (b : Bounds) : 0 ≤ b.firstR := by
  have := b.momentConstant_pos
  unfold firstR
  positivity

theorem Bounds.scaleRemainderConstant_nonneg (b : Bounds) : 0 ≤ b.scaleRemainderConstant := by
  have := b.firstR_nonneg
  have := b.upper
  unfold scaleRemainderConstant secondR
  positivity

theorem Model.weighted_R_one (i k : Fin n) :
    (∫ Y, |primaryProduct i k Y| * M.R i k Y ∂M.P) ≤ b.firstR * M.V := by
  have he := M.weighted_R i k (m := 1) one_pos
  simp only [pow_one, Nat.cast_one] at he
  exact he.trans_eq (by unfold Bounds.firstR; ring)

theorem Model.weighted_R_two (i k : Fin n) :
    (∫ Y, |primaryProduct i k Y| * M.R i k Y ^ 2 ∂M.P) ≤ b.secondR * M.V ^ 2 := by
  have he := M.weighted_R i k (m := 2) (by decide)
  rw [Nat.cast_ofNat] at he
  exact he.trans_eq (by unfold Bounds.secondR; ring)

/-- The weighted scale remainder before summing over pairs. -/
theorem Model.weighted_scale_remainder (hv : M.smallCentering) (i k : Fin n) :
    (∫ Y, |primaryProduct i k Y| * |M.Δψ i k Y - M.linearScale i k Y| ∂M.P) ≤
      b.scaleRemainderConstant * M.V ^ 2 := by
  have he := weighted_remainder_le (M.allMoments_primaryProduct i k) (M.allMoments_R i k)
    (X := fun Y ↦ M.Δψ i k Y - M.linearScale i k Y) (M.scale_remainder hv i k)
  have := b.upper
  have := M.target_pos
  exact he.trans ((add_le_add (mul_le_mul_of_nonneg_left (M.weighted_R_one i k)
    (by positivity : 0 ≤ 8 * ((2 * b.C + 1) * M.V)))
    (mul_le_mul_of_nonneg_left (M.weighted_R_two i k) (by norm_num : (0 : ℝ) ≤ 8))).trans_eq
      (by unfold Bounds.scaleRemainderConstant; ring))

end TMO
