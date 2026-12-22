/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.TransferEndpoint
import Mathlib.Tactic.Ring

/-!
# The common-row correction in the fixed-bank comparison

For each primary realization the correction to the conditional
covariance depends on the repeated row only. Thus its unrestricted
sum over the two other rows vanishes before integration.
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Finset Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {χ δ : ℝ}

theorem Model.removed_moments (i k : Fin n) : AllMoments M.P (M.removed i k) := by
  have hm : Measurable (fun x ↦ removalCov M.units.mat (projection x) i k) := by
    simp only [removalCov, congruence_apply, Matrix.sub_apply, projection, Matrix.of_apply,
      residualWeight]
    fun_prop
  exact (M.loadMax_moments i k i k).of_abs_le (hm.comp measurable_primary).aestronglyMeasurable
    (.of_forall fun Y ↦ M.abs_removed (by simp [pairRows]) (by simp [pairRows]) Y)

noncomputable def Model.transferCorrection (χ : ℝ) (i j k : Fin n) :=
  ∫ Y, primaryFourth i j i k Y * (M.removed i i Y * χ) ∂M.P

theorem Model.correction_integrable (χ : ℝ) (i j k : Fin n) :
    Integrable (fun Y ↦ primaryFourth i j i k Y * (M.removed i i Y * χ)) M.P :=
  ((M.primaryFourth_moments i j i k).mul ((M.removed_moments i i).mul_const χ)).integrable

theorem Model.transferCorrection_cancel (χ : ℝ) :
    (∑ i, ∑ j, ∑ k, M.transferCorrection χ i j k) = 0 := by
  have hz (Y : Data n d) :
      (∑ i, ∑ j, ∑ k, primaryFourth i j i k Y * (M.removed i i Y * χ)) = 0 := by
    simpa only [add_zero, primaryFourth, primaryProduct] using
      sum_centered_triple (primary Y) (fun i ↦ M.removed i i Y * χ)
        (fun _ ↦ 0) (fun _ ↦ 0) (sum_center (Y 0))
  have ht (i j : Fin n) : (∑ k, M.transferCorrection χ i j k) =
      ∫ Y, ∑ k, primaryFourth i j i k Y * (M.removed i i Y * χ) ∂M.P :=
    (integral_finsetSum _ fun k _ ↦ M.correction_integrable χ i j k).symm
  have hi (i j) := integrable_finsetSum univ fun k _ ↦ M.correction_integrable χ i j k
  have hj (i : Fin n) : (∑ j, ∑ k, M.transferCorrection χ i j k) =
      ∫ Y, ∑ j, ∑ k, primaryFourth i j i k Y * (M.removed i i Y * χ) ∂M.P := by
    simp_rw [ht]
    exact (integral_finsetSum _ fun j _ ↦ hi i j).symm
  simp_rw [hj]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  simp only [hz, integral_zero]

theorem Model.transferCorrection_bound (h : TransferRegime M)
    (hχ : |χ| ≤ M.transferTripleFactor δ) (i j k : Fin n) :
    |M.transferCorrection χ i j k| ≤ M.transferTripleFactor δ * (b.loadMoment 1 * M.V) := by
  have hh := ((M.primaryFourth_moments i j i k).abs.mul (M.loadMax_moments i j i k)).integrable
  have hp := M.transferTripleFactor_nonneg h δ
  refine abs_integral_le_integral_abs.trans ((integral_mono (M.correction_integrable χ i j k).abs
    (hh.const_mul (M.transferTripleFactor δ)) ?_).trans ?_)
  · intro Y
    dsimp only
    rw [abs_mul, abs_mul]
    have hi : i ∈ pairRows i j i k := by simp [pairRows]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (M.abs_removed hi hi Y) hχ
      (abs_nonneg _) (M.target_pos.le.trans (M.loadMax_lower i j i k Y)))
      (abs_nonneg _)).trans_eq (by ring)
  rw [integral_const_mul]
  have hu := M.weighted_loadMax i j i k 1
  simp only [pow_one] at hu
  exact mul_le_mul_of_nonneg_left hu hp

end TMO
