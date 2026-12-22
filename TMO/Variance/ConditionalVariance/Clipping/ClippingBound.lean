/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.CovarianceClasses
import Mathlib.Tactic.Ring

/-!
# Contribution of the entries removed by clipping
-/

@[expose] public section
open MeasureTheory ELU Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- An unclipped block gives exactly the same covariance of the two events. -/
theorem Model.clippingChange_zero (δ : ℝ) (i j k l : Fin n) (Y : Data n d)
    (h : ∀ a, |M.blockEntry i j k l Y a| ≤ b.clipRadius) :
    M.clippingChange δ i j k l Y = 0 := by
  have he : pairBlock (M.projectedCov (primary Y)) i j k l =
      pairBlock (M.clippedCov Y) i j k l := by
    ext a u
    have ht : |M.entryChange a u Y| ≤ b.clipRadius := h (a,u)
    change M.projectedCov (primary Y) a u =
      M.centeredCov a u + clipIncrement b.clipRadius (M.entryChange a u Y)
    simp only [clipIncrement, ht, ite_true]
    rw [entryChange, add_sub_cancel]
  unfold clippingChange Ψ
  rw [he, sub_self]

noncomputable def Bounds.clippingConstant (b : Bounds) : ℝ :=
  16 * ((4 * b.C ^ 2) ^ 2 * (b.momentConstant * 3) ^ 3) / b.clipRadius ^ 3

theorem Bounds.clippingConstant_pos (b : Bounds) : 0 < b.clippingConstant := by
  have := b.clipRadius_pos
  have := b.momentConstant_pos
  have := b.upper
  unfold clippingConstant
  positivity

/-- Display `eq: feasible class weighted raw perturbation third moment`
applied on the at most sixteen entries of the block. -/
theorem Model.clipping_term_bound (h : VarianceRegime M) (δ : ℝ) (i j k l : Fin n) :
    |∫ Y, primaryFourth i j k l Y * M.clippingChange δ i j k l Y ∂M.P| ≤
      b.clippingConstant * M.V ^ 3 := by
  let := blockIndex_nonempty i j k l
  have ht := integral_clipping_bound (X := M.blockEntry i j k l) b.clipRadius_pos
    (M.primaryFourth_moments i j k l) (fun a ↦ M.allMoments_entryChange a.1 a.2)
    (M.integrable_clippingChange h δ i j k l) (fun Y ↦ M.abs_Ψ_sub _ _ δ i j k l)
    (M.clippingChange_zero δ i j k l) 3
    (fun a ↦ M.weighted_fourth_entry i j k l a.1 a.2 (by decide))
  have := b.clipRadius_pos
  have := b.momentConstant_pos
  have := M.target_pos
  refine ht.trans (le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (blockIndex_card i j k l) (by positivity))
      (by positivity)) ?_)
  norm_num only [Nat.cast_ofNat]
  unfold Bounds.clippingConstant
  exact le_of_eq (by ring)

/-- Part (i) of `lem: feasible product screening covariance classes`. -/
theorem Model.classOne_bound (h : VarianceRegime M) (δ : ℝ) :
    |M.classOne δ| ≤ b.clippingConstant * M.V ^ 3 := by
  let : NeZero n := ⟨by have := M.three_le; omega⟩
  exact abs_quadAverage_uniform (M.clipping_term_bound h δ)

end TMO
