/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.EqualPairContribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local weighted bounds for a quadratic cross term
-/

@[expose] public section
open ELU MeasureTheory Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

noncomputable def Bounds.blockSquareConstant (b : Bounds) : ℝ :=
  2 * (3 ^ 2 * exp 2 * (16 * (4 * b.C ^ 2) ^ 2) * b.momentConstant ^ 2)

theorem Bounds.blockSquareConstant_nonneg (b : Bounds) : 0 ≤ b.blockSquareConstant := by
  unfold blockSquareConstant
  positivity

theorem Model.block_weighted_exp_two (h : VarianceRegime M) (i j k l : Fin n) :
    Integrable (fun Y ↦ |primaryFourth i j k l Y| * M.blockDelta i j k l Y ^ 2 *
      exp (32 * M.level * M.blockDelta i j k l Y)) M.P ∧
    (∫ Y, |primaryFourth i j k l Y| * M.blockDelta i j k l Y ^ 2 *
      exp (32 * M.level * M.blockDelta i j k l Y) ∂M.P) ≤ b.blockSquareConstant * M.V ^ 2 := by
  have hl : 0 ≤ M.level := zero_le_one.trans (M.level_one h.log)
  have hs := h.series
  unfold perturbationSize at hs
  have ht : 2 ^ 2 * exp 1 * (b.momentConstant * M.V) * (32 * M.level) ≤ 1 / 2 := by
    linarith only [hs]
  have hu := M.weighted_block_exp i j k l 2 (by positivity) ht
  refine ⟨hu.1, hu.2.trans_eq ?_⟩
  unfold Bounds.blockSquareConstant
  norm_num
  ring

noncomputable def Bounds.blockSumConstant (b : Bounds) : ℝ :=
  32 * (4 * b.C ^ 2) ^ 2 + b.blockSquareConstant

theorem Bounds.blockSumConstant_nonneg (b : Bounds) : 0 ≤ b.blockSumConstant :=
  add_nonneg (by positivity) b.blockSquareConstant_nonneg

/-- Apply the orders zero and two of the weighted exponential estimate. -/
theorem Model.block_weighted_exp_sum (h : VarianceRegime M) (i j k l : Fin n)
    {a : ℝ} (ha : 0 ≤ a) :
    let f := fun Y ↦ |primaryFourth i j k l Y| * (a + M.blockDelta i j k l Y ^ 2) *
      exp (32 * M.level * M.blockDelta i j k l Y)
    Integrable f M.P ∧ (∫ Y, f Y ∂M.P) ≤ b.blockSumConstant * (a + M.V ^ 2) := by
  obtain ⟨hi,h0⟩ := M.block_weighted_exp_zero h i j k l
  obtain ⟨hj,h2⟩ := M.block_weighted_exp_two h i j k l
  have he (u v w : ℝ) : u * (a + v ^ 2) * w = a * (u * w) + u * v ^ 2 * w := by ring
  dsimp only
  simp only [he]
  refine ⟨(hi.const_mul a).add hj,?_⟩
  rw [integral_add (hi.const_mul a) hj, integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h0 ha) h2).trans ?_
  unfold Bounds.blockSumConstant
  linarith only [mul_nonneg b.blockSquareConstant_nonneg ha,
    mul_nonneg (sq_nonneg (4 * b.C ^ 2)) (sq_nonneg M.V)]

end TMO
