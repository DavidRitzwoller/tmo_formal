/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.Residualization.ScaleRemainder
public import ELU.Algebra.FiniteSums.ComplementCancellation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cancellation in the aggregate scale change

Use `eq: centering cancellation` before taking absolute values. The linear
part on the null set equals the negative of the sparse linear part.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Finset Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Expected linear term, including the original product weight. -/
noncomputable def Model.linearEffect (i k : Fin n) : ℝ :=
  ∫ Y, primaryProduct i k Y * M.linearScale i k Y ∂M.P

theorem Model.linearEffect_bound (i k : Fin n) : |M.linearEffect i k| ≤ b.firstR * M.V := by
  refine (abs_integral_mul_le_abs M.P (primaryProduct i k) (M.linearScale i k)).trans ?_
  refine le_trans ?_ (M.weighted_R_one i k)
  apply integral_mono_of_nonneg (.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    ((M.allMoments_primaryProduct i k).abs.mul (M.allMoments_R i k)).integrable
  exact .of_forall fun Y ↦ mul_le_mul_of_nonneg_left (M.linearScale_bound i k Y) (abs_nonneg _)

theorem Model.scaleEffect_error (hv : M.smallCentering) (i k : Fin n) :
    |M.scaleEffect i k - M.linearEffect i k| ≤ b.scaleRemainderConstant * M.V ^ 2 := by
  have hw := M.allMoments_primaryProduct i k
  rw [scaleEffect, linearEffect, ← integral_sub
    (hw.mul (M.allMoments_change_scale i k)).integrable
    (hw.mul (M.allMoments_linearScale i k)).integrable]
  simp_rw [← mul_sub]
  exact (abs_integral_mul_le_abs _ _ _).trans (M.weighted_scale_remainder hv i k)

/-- Pointwise identity, valid even though the diagonal changes depend
on every primary coordinate. -/
theorem Model.centering_cancellation (Y : Data n d) :
    (∑ i, ∑ k, primaryProduct i k Y * M.linearScale i k Y) = 0 :=
  sum_centered_pair (sum_center (Y 0)) (fun i ↦ M.entryChange i i Y)

theorem Model.linearEffect_sum : (∑ i, ∑ k, M.linearEffect i k) = 0 := by
  have hh (i k : Fin n) := ((M.allMoments_primaryProduct i k).mul
    (M.allMoments_linearScale i k)).integrable
  have he (i : Fin n) : (∑ k, M.linearEffect i k) =
      ∫ Y, ∑ k, primaryProduct i k Y * M.linearScale i k Y ∂M.P :=
    (integral_finsetSum _ fun k _ ↦ hh i k).symm
  simp_rw [he]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hh i k]
  simp only [M.centering_cancellation, integral_zero]

noncomputable def Bounds.nullScaleConstant (b : Bounds) : ℝ :=
  2 * b.firstR + b.scaleRemainderConstant * b.C

theorem Bounds.nullScaleConstant_nonneg (b : Bounds) : 0 ≤ b.nullScaleConstant := by
  exact add_nonneg (mul_nonneg (by norm_num) b.firstR_nonneg)
    (mul_nonneg b.scaleRemainderConstant_nonneg b.upper.le)

/-- The signed scale aggregate in part (i), prior to applying the
uniform derivative bound. -/
theorem Model.nullScale_bound (hv : M.smallCentering) :
    |M.nullScale| ≤ b.nullScaleConstant * ((s : ℝ) / n * M.V) := by
  have hn := M.n_pos
  have hV := M.target_pos
  have hs : 1 ≤ (s : ℝ) := by exact_mod_cast M.sparsity_pos
  have hb := mul_nonneg b.firstR_nonneg hV.le
  have hc := mul_nonneg b.scaleRemainderConstant_nonneg (sq_nonneg M.V)
  have ht := abs_zero_entries_of_cancellation (fun i k ↦ M.units.mat i k)
    M.scaleEffect M.linearEffect M.sparse M.linearEffect_sum hb hc
    M.linearEffect_bound (fun i k _ ↦ M.scaleEffect_error hv i k)
  rw [Fintype.card_fin] at ht
  rw [nullScale, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
  refine (div_le_div_of_nonneg_right ht (sq_nonneg _)).trans ?_
  have he : M.V ≤ b.C * ((s : ℝ) / n) := M.target_bounds.2.trans (by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right b.upper.le hs) hn.le)
  calc
    _ = ((s : ℝ) + 1) / n * (b.firstR * M.V) + b.scaleRemainderConstant * M.V * M.V := by
      field_simp
    _ ≤ (2 * s : ℝ) / n * (b.firstR * M.V) + b.scaleRemainderConstant * (b.C * (s / n)) * M.V := by
      exact add_le_add (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) hn.le) hb)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he b.scaleRemainderConstant_nonneg) hV.le)
    _ = _ := by unfold Bounds.nullScaleConstant; ring

/-- Multiply the signed estimate by the scale gradient. -/
theorem Model.nullScale_term (hv : M.smallCentering) (δ : ℝ)
    {L : ℝ} (hβ : |M.β δ| ≤ L * √d) :
    |M.β δ * M.nullScale| ≤ L * b.nullScaleConstant * ((s : ℝ) / n * M.V * √d) := by
  rw [abs_mul]
  exact (mul_le_mul hβ (M.nullScale_bound hv) (abs_nonneg _) ((abs_nonneg _).trans hβ)).trans_eq
    (by ring)

end TMO
