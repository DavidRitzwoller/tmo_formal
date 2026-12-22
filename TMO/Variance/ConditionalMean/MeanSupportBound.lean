/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalMean.MeanSupportComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Aggregating the support part of the conditional mean difference
-/

@[expose] public section
open MeasureTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {B : ℝ} (M : Model b n d s)

/-- The off-diagonal comparison has no normal approximation error. -/
theorem Model.mean_offdiagonal_norm (h : VarianceRegime M) {i j : Fin n} (hij : i ≠ j)
    (δ : ℝ) :
    lpNorm (M.meanSupport δ i j) 2 M.P ≤ 128 / b.c * √d * b.rawFirst * M.V := by
  have := b.lower
  have := b.rawFirst_nonneg
  have := M.target_pos
  unfold meanSupport
  split
  · rw [lpNorm_zero]
    positivity
  · simpa only [zero_mul, zero_add] using M.weighted_raw_first i j
      (F := M.populationChange i j δ) (le_refl (0 : ℝ)) (by positivity : 0 ≤ 128 / b.c * √d)
      (fun Y ↦ by simpa only [zero_add] using M.off_diagonal_change h hij δ Y)

theorem Model.mean_diagonal_norm (hB : BerryEsseen.{0} B) (hb : 0 ≤ B)
    (h : VarianceRegime M) (i : Fin n) (δ : ℝ) :
    lpNorm (M.meanSupport δ i i) 2 M.P ≤
      b.strongConstant B / √d + 36 * √d * b.rawFirst * M.V := by
  have := b.lower
  have := b.upper
  simp only [meanSupport, M.units.diagonal, one_ne_zero, ite_false]
  refine (M.weighted_raw_first i i
    (by positivity : 0 ≤ 256 * B * ((b.C / b.c) / √d)) (by positivity : 0 ≤ 36 * √d)
    (M.diagonal_change hB hb h i δ)).trans_eq ?_
  unfold Bounds.strongConstant
  ring

/-- Part (ii) of `lem: conditional mean residualization aggregates`. -/
theorem Model.mean_support_norm (hB : BerryEsseen.{0} B) (hb : 0 ≤ B)
    (h : VarianceRegime M) (δ : ℝ) :
    lpNorm (pairAverage (M.meanSupport δ)) 2 M.P ≤
      b.strongConstant B / b.c * (M.V / √d) +
      (128 / b.c * b.rawFirst) * (M.V * (s * √d / n)) +
      36 * b.rawFirst / b.c * (M.V ^ 2 * √d) := by
  have hc := b.lower
  have hn := M.n_pos
  have hp := M.target_pos
  have hf := b.rawFirst_nonneg
  have hC := b.strongConstant_nonneg hb
  let : NeZero n := ⟨by have := M.three_le; omega⟩
  have ht := lpNorm_pairAverage_diagonal (fun i j ↦ M.units.mat i j)
    (M.memLp_meanSupport δ) one_le_two M.sparse (fun i j hij ↦ by simp [meanSupport, hij])
    (by positivity : 0 ≤ 128 / b.c * √d * b.rawFirst * M.V)
    (fun _ _ hij ↦ M.mean_offdiagonal_norm h hij δ) (fun i ↦ M.mean_diagonal_norm hB hb h i δ)
  rw [Fintype.card_fin] at ht
  have hi : 1 / (n : ℝ) ≤ M.V / b.c := by
    rw [le_div_iff₀ hc, one_div, inv_mul_eq_div]
    exact M.target_bounds.1
  have hd := mul_le_mul_of_nonneg_right hi
    (by positivity : 0 ≤ b.strongConstant B / √d + 36 * √d * b.rawFirst * M.V)
  refine ht.trans ?_
  rw [add_div, div_eq_inv_mul (b.strongConstant B / √d + 36 * √d * b.rawFirst * M.V),
    ← one_div]
  exact (add_le_add_left hd _).trans_eq (by ring)

end TMO
