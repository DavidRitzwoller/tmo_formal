/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.NullPairs.FourLinearBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restricting the four-row linear term to the spatial nulls
-/

@[expose] public section
open ELU Real MeasureTheory Matrix Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

noncomputable def Model.effectWeight (u v : Fin n) : ℝ :=
  4 * (b.blockFirst * M.V) * M.singleBound u v

theorem Model.effectWeight_nonneg (u v : Fin n) : 0 ≤ M.effectWeight u v :=
  mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg b.blockFirst_nonneg M.target_pos.le))
    (M.singleBound_nonneg u v)

theorem Model.fourEffect_bound (h : VarianceRegime M) (δ : ℝ) (i j k l : Fin n) :
    |M.fourEffect δ i j k l| ≤ quadCross (offWeight M.effectWeight) i j k l := by
  let W := quadCross (offWeight M.singleBound) i j k l
  have hw : 0 ≤ W := quadCross_nonneg (offWeight_nonneg M.singleBound_nonneg) i j k l
  have hi := ((M.primaryFourth_moments i j k l).abs.mul (M.blockDelta_moments i j k l)).integrable
  have he : offWeight M.effectWeight =
      fun u v ↦ 4 * (b.blockFirst * M.V) * offWeight M.singleBound u v := by
    funext u v
    simp only [offWeight, effectWeight]
    split <;> simp
  rw [he, quadCross_scale]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (M.integrable_fourLinear δ i j k l).abs (hi.const_mul (4 * W))
    ?_).trans ?_
  · intro Y
    dsimp only
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (M.fourLinear_bound h δ i j k l Y)
      (abs_nonneg _)).trans_eq ?_
    unfold W
    ring
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (M.weighted_first i j k l) (by positivity)).trans_eq
    (by unfold W; ring)

theorem Model.centered_square_sum :
    (∑ u, ∑ v, M.centeredCov u v ^ 2) ≤ (n : ℝ) ^ 2 * (b.C ^ 3 * M.V) := by
  refine (sum_le_sum fun u _ ↦ M.centered_squared_row u).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

noncomputable def Bounds.restrictedLinear (b : Bounds) : ℝ :=
  4 * b.blockFirst * b.singleFactor * b.C ^ 3

theorem Bounds.restrictedLinear_nonneg (b : Bounds) : 0 ≤ b.restrictedLinear := by
  have := b.blockFirst_nonneg
  have := b.singleFactor_nonneg
  have := b.upper
  unfold restrictedLinear
  positivity

theorem Model.effectWeight_sum :
    (∑ u, ∑ v, M.effectWeight u v) ≤
      (Fintype.card (Fin n) : ℝ) ^ 2 * (b.restrictedLinear * M.V ^ 2 * √d) := by
  have := b.blockFirst_nonneg
  have := b.singleFactor_nonneg
  have := M.target_pos
  simp only [effectWeight, singleBound, ← Finset.mul_sum, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left M.centered_square_sum
    (by positivity)) (by positivity)).trans_eq ?_
  unfold Bounds.restrictedLinear
  ring

/-- The excluded completions have at most five additional coincidences
and two support restrictions. This gives the required sparsity rate. -/
theorem Model.restricted_fourEffect (h : VarianceRegime M) (δ : ℝ) :
    |quadPart (disjointZeros (fun i j ↦ M.units.mat i j)) (M.fourEffect δ)| ≤
      36 * b.restrictedLinear * M.V ^ 2 * (s * √d / n) := by
  have hn : 0 < n := by have := M.three_le; omega
  let : NeZero n := ⟨hn.ne'⟩
  refine (quadPart_disjoint_rate M.sparse (fun i j ↦ M.units.psd.1.apply j i)
    M.sparsity_pos M.effectWeight_nonneg M.effectWeight_sum (M.fourEffect_cancel δ)
    (fun i j k l _ ↦ M.fourEffect_bound h δ i j k l)).trans_eq ?_
  rw [Fintype.card_fin]
  ring

end TMO
