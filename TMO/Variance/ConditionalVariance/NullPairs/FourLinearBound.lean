/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.NullPairs.FourLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounding the linear correction off the fourth class
-/

@[expose] public section
open ELU Real MeasureTheory Matrix Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

noncomputable def Bounds.singleFactor (b : Bounds) : ℝ :=
  (b.c / 2)⁻¹ * ((b.c / 4)⁻¹ ^ 2 * 96)

theorem Bounds.singleFactor_nonneg (b : Bounds) : 0 ≤ b.singleFactor := by
  have := b.lower
  unfold singleFactor
  positivity

noncomputable def Model.singleBound (u v : Fin n) : ℝ :=
  b.singleFactor * √d * M.centeredCov u v ^ 2

theorem Model.singleBound_nonneg (u v : Fin n) : 0 ≤ M.singleBound u v :=
  mul_nonneg (mul_nonneg b.singleFactor_nonneg (sqrt_nonneg _)) (sq_nonneg _)

theorem Model.fourWeights_bound (h : VarianceRegime M) (δ : ℝ) (p : CrossPosition)
    (t : Fin 2) (u v : Fin n) :
    |M.leftWeight δ p t u v| ≤ offWeight M.singleBound u v ∧
    |M.rightWeight δ p t u v| ≤ offWeight M.singleBound u v := by
  have hc := b.lower
  unfold leftWeight rightWeight offWeight
  by_cases huv : u = v
  · simp [huv]
  simp only [ite_eq_right huv]
  have hm := M.measurable_pairEvent δ
  have he := M.pairEvent_even δ
  have ht := singleCrossScore_weights p.1 p.2 (by positivity : 0 < b.c / 2)
    (by linarith) (M.centered_cross_gap h huv) hm hm he he t
  dsimp only at ht
  rw [Fintype.card_fin, show 3 * b.c / 4 - b.c / 2 = b.c / 4 by ring] at ht
  have hk : (b.c / 2)⁻¹ * ((|M.centeredCov u v| / (b.c / 4)) ^ 2 * noiseSize d 2 1 1) ≤
      M.singleBound u v := by
    have hp : noiseSize d 2 1 1 ≤ 96 * √d := by
      unfold noiseSize
      push_cast
      linarith only [M.pair_level_one h]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) (by positivity)).trans_eq ?_
    rw [div_pow, sq_abs, singleBound, Bounds.singleFactor]
    ring
  exact ⟨ht.1.trans hk, ht.2.trans hk⟩

theorem Model.fourPiece_bound (h : VarianceRegime M) (δ : ℝ) (i j k l : Fin n)
    (Y : Data n d) (p : CrossPosition) :
    |M.fourPiece δ i j k l Y p| ≤ 4 * M.blockDelta i j k l Y *
      offWeight M.singleBound (![i,j] p.1) (![k,l] p.2) := by
  let u := ![i,j] p.1
  let v := ![k,l] p.2
  let W := offWeight M.singleBound u v
  let Δ := M.blockDelta i j k l Y
  have hl (t : Fin 2) : |M.rowIncrement (![i,j] t) Y * M.leftWeight δ p t u v| ≤ Δ * W := by
    rw [abs_mul]
    exact mul_le_mul (M.clipped_left_change i j k l Y t t) (M.fourWeights_bound h δ p t u v).1
      (abs_nonneg _) (M.blockDelta_nonneg _ _ _ _ _)
  have hr (t : Fin 2) : |M.rowIncrement (![k,l] t) Y * M.rightWeight δ p t u v| ≤ Δ * W := by
    rw [abs_mul]
    exact mul_le_mul (M.clipped_right_change i j k l Y t t) (M.fourWeights_bound h δ p t u v).2
      (abs_nonneg _) (M.blockDelta_nonneg _ _ _ _ _)
  unfold fourPiece
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (hl 0) (hl 1)))
    ((abs_add_le _ _).trans (add_le_add (hr 0) (hr 1)))).trans_eq ?_)
  unfold Δ W u v
  ring

theorem Model.fourLinear_bound (h : VarianceRegime M) (δ : ℝ) (i j k l : Fin n)
    (Y : Data n d) :
    |M.fourLinear δ i j k l Y| ≤ 4 * M.blockDelta i j k l Y *
      quadCross (offWeight M.singleBound) i j k l := by
  rw [fourLinear, quadCross_eq, Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun p _ ↦ M.fourPiece_bound h δ i j k l Y p)

end TMO
