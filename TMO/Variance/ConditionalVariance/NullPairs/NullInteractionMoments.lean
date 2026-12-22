/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.NullPairs.NullInteraction
public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.WeightedBlockSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The interaction terms after multiplication by the residual product

Use the three weighted local perturbation moments in
`eq: feasible class interaction aggregate` and
`eq: feasible class cross entry aggregate`.
-/

@[expose] public section
open ELU Real MeasureTheory
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

theorem Model.block_weighted_exp_one (h : VarianceRegime M) (i j k l : Fin n) :
    Integrable (fun Y ↦ |primaryFourth i j k l Y| * M.blockDelta i j k l Y *
      exp (32 * M.level * M.blockDelta i j k l Y)) M.P ∧
    (∫ Y, |primaryFourth i j k l Y| * M.blockDelta i j k l Y *
      exp (32 * M.level * M.blockDelta i j k l Y) ∂M.P) ≤ 4 * exp 1 * b.blockFirst * M.V := by
  have hl : 0 ≤ M.level := zero_le_one.trans (M.level_one h.log)
  have hs := h.series
  unfold perturbationSize at hs
  have ht : 2 ^ 1 * exp 1 * (b.momentConstant * M.V) * (32 * M.level) ≤ 1 / 2 := by
    linarith only [hs]
  have hu := M.weighted_block_exp i j k l 1 (by positivity) ht
  simp only [pow_one, Nat.cast_one] at hu
  exact ⟨hu.1, hu.2.trans_eq (by unfold Bounds.blockFirst; ring)⟩

noncomputable def Bounds.fourMoment (b : Bounds) : ℝ :=
  b.blockSumConstant + 4 * exp 1 * b.blockFirst

theorem Bounds.fourMoment_nonneg (b : Bounds) : 0 ≤ b.fourMoment :=
  add_nonneg b.blockSumConstant_nonneg (mul_nonneg (by positivity) b.blockFirst_nonneg)

theorem Model.interaction_moments (h : VarianceRegime M) (i j k l : Fin n) :
    let f := fun Y ↦ |primaryFourth i j k l Y| *
      M.interactionWeight i j k l (M.blockDelta i j k l Y) *
      exp (32 * M.level * M.blockDelta i j k l Y)
    Integrable f M.P ∧ (∫ Y, f Y ∂M.P) ≤ b.fourMoment * M.interactionWeight i j k l M.V := by
  obtain ⟨hi,h0⟩ := M.block_weighted_exp_zero h i j k l
  obtain ⟨hj,h1⟩ := M.block_weighted_exp_one h i j k l
  obtain ⟨hk,h2⟩ := M.block_weighted_exp_two h i j k l
  let a := quadInteraction (fun u v ↦ |M.centeredCov u v|) i j k l
  let z := 6 * crossSize (pairCross M.centeredCov i j k l)
  have ha : 0 ≤ a := quadInteraction_nonneg (fun _ _ ↦ abs_nonneg _) i j k l
  have hz : 0 ≤ z := mul_nonneg (by norm_num) (crossSize_nonneg _)
  have he (u v w : ℝ) :
      u * M.interactionWeight i j k l v * w =
        a * (u * w) + z * (u * v * w) + 12 * (u * v ^ 2 * w) := by
    rw [M.interactionWeight_expand]
    unfold a z
    ring
  dsimp only
  simp only [he]
  have hx := (hi.const_mul a).add (hj.const_mul z)
  refine ⟨hx.add (hk.const_mul 12), ?_⟩
  simp only [Pi.add_def] at hx
  rw [integral_add hx (hk.const_mul 12), integral_add (hi.const_mul a) (hj.const_mul z),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hp : 0 ≤ 4 * exp 1 * b.blockFirst := mul_nonneg (by positivity) b.blockFirst_nonneg
  have hv := M.target_pos
  have hu : 32 * (4 * b.C ^ 2) ^ 2 ≤ b.fourMoment :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right b.blockSquareConstant_nonneg) hp
  have ht : 4 * exp 1 * b.blockFirst ≤ b.fourMoment :=
    le_add_of_nonneg_left b.blockSumConstant_nonneg
  have hw : b.blockSquareConstant ≤ b.fourMoment :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) hp
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h0.trans hu) ha)
    (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right ht hv.le)) hz))
    (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right hw (sq_nonneg _)))
      (by norm_num))).trans_eq ?_
  rw [M.interactionWeight_expand]
  unfold a z
  ring

end TMO
