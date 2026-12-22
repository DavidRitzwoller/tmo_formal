/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.SupportedPairs.FourRowChange
import Mathlib.Tactic.Ring

/-!
# Integrating the four-row perturbation bound

The margin comparison is evaluated at the centered cross block.
Consequently the first and second powers of the perturbation suffice
in `eq: feasible class third contribution weighted bound`.
-/

@[expose] public section
open ELU MeasureTheory Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {i j k l : Fin n}

noncomputable def Bounds.blockFirst (b : Bounds) : ℝ :=
  16 * (4 * b.C ^ 2) ^ 2 * b.momentConstant

noncomputable def Bounds.blockSecond (b : Bounds) : ℝ :=
  16 * (4 * b.C ^ 2) ^ 2 * (b.momentConstant * 2) ^ 2

theorem Bounds.blockFirst_nonneg (b : Bounds) : 0 ≤ b.blockFirst :=
  mul_nonneg (by positivity) b.momentConstant_pos.le

theorem Bounds.blockSecond_nonneg (b : Bounds) : 0 ≤ b.blockSecond := by
  unfold blockSecond
  positivity

theorem Model.weighted_first (i j k l : Fin n) :
    (∫ Y, |primaryFourth i j k l Y| * M.blockDelta i j k l Y ∂M.P) ≤ b.blockFirst * M.V := by
  have ht := M.weighted_block i j k l 1
  simp only [pow_one, Nat.cast_one, mul_one] at ht
  exact ht.trans_eq (by unfold Bounds.blockFirst; ring)

theorem Model.weighted_second (i j k l : Fin n) :
    (∫ Y, |primaryFourth i j k l Y| * M.blockDelta i j k l Y ^ 2 ∂M.P) ≤
      b.blockSecond * M.V ^ 2 := by
  have ht := M.weighted_block i j k l 2
  exact ht.trans_eq (by unfold Bounds.blockSecond; norm_num; ring)

theorem Model.four_row_weighted (h : VarianceRegime M) (hd : fourDistinct i j k l) (δ : ℝ) :
    |M.clippedTerm δ i j k l| ≤ M.fourCoefficient i j k l * (b.blockFirst * M.V) +
      32 * b.crossFactor * (b.blockSecond * M.V ^ 2) := by
  let K := M.fourCoefficient i j k l
  let L := 32 * b.crossFactor
  have hi := (M.primaryFourth_moments i j k l).abs
  have hj := M.blockDelta_moments i j k l
  have hu := (hi.mul hj).integrable.const_mul K
  have hv := (hi.mul (hj.pow 2)).integrable.const_mul L
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (M.integrable_clippedChange h δ i j k l).abs (hu.add hv) ?_).trans ?_)
  · intro Y
    simp only [Pi.add_apply, abs_mul]
    refine (mul_le_mul_of_nonneg_left (M.four_row_change h hd δ Y) (abs_nonneg _)).trans_eq ?_
    unfold K L
    ring
  simp only [Pi.add_apply]
  rw [integral_add hu hv, integral_const_mul, integral_const_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (M.weighted_first i j k l) (M.fourCoefficient_nonneg i j k l))
    (mul_le_mul_of_nonneg_left (M.weighted_second i j k l)
      (mul_nonneg (by norm_num) b.crossFactor_nonneg))

end TMO
