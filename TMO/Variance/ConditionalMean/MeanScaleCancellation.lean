/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalMean.MeanScaleExpansion
public import ELU.Algebra.FiniteSums.ComplementCancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cancellation of the linear scale effect before taking the second moment
-/

@[expose] public section
open MeasureTheory ELU Finset Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

noncomputable def Model.nullQuadratic (i j : Fin n) : Data n d → ℝ :=
  if M.units.mat i j = 0 then
    fun Y ↦ primaryProduct i j Y * (M.rawScale i j Y - M.rawLinear i j Y) else 0

noncomputable def Model.supportLinear (i j : Fin n) : Data n d → ℝ :=
  if M.units.mat i j = 0 then 0 else fun Y ↦ primaryProduct i j Y * M.rawLinear i j Y

theorem Model.memLp_nullQuadratic (i j : Fin n) : MemLp (M.nullQuadratic i j) 2 M.P := by
  unfold nullQuadratic
  split
  · exact ((M.allMoments_primaryProduct i j).mul
      ((M.allMoments_rawScale i j).sub (M.allMoments_rawLinear i j))) 2 (by simp)
  · exact MemLp.zero

theorem Model.memLp_supportLinear (i j : Fin n) : MemLp (M.supportLinear i j) 2 M.P := by
  unfold supportLinear
  split
  · exact MemLp.zero
  · exact ((M.allMoments_primaryProduct i j).mul (M.allMoments_rawLinear i j)) 2 (by simp)

/-- `eq: conditional mean scale linear cancellation` is pointwise. -/
theorem Model.raw_linear_sum (Y : Data n d) :
    (∑ i, ∑ j, primaryProduct i j Y * M.rawLinear i j Y) = 0 :=
  sum_centered_pair (sum_center (Y 0)) (fun i ↦ M.projectedCov (primary Y) i i - 1)

/-- `eq: conditional mean null scale exact decomposition`. -/
theorem Model.mean_scale_decomposition :
    pairAverage M.meanScale = pairAverage M.nullQuadratic - pairAverage M.supportLinear := by
  funext Y
  have he (i j : Fin n) : M.meanScale i j Y =
      M.nullQuadratic i j Y - M.supportLinear i j Y + primaryProduct i j Y * M.rawLinear i j Y := by
    by_cases h : M.units.mat i j = 0
    · simp only [meanScale, nullQuadratic, supportLinear, h, ite_true, Pi.zero_apply]
      ring
    · simp [meanScale, nullQuadratic, supportLinear, h]
  simp only [pairAverage, Pi.sub_apply, he, sum_add_distrib, sum_sub_distrib, M.raw_linear_sum,
    add_zero, sub_div]

theorem Model.null_quadratic_norm :
    lpNorm (pairAverage M.nullQuadratic) 2 M.P ≤ b.rawSecond * M.V ^ 2 := by
  have ht := mul_nonneg b.rawSecond_nonneg (sq_nonneg M.V)
  refine lpNorm_pairAverage_uniform M.memLp_nullQuadratic one_le_two ht (fun i j ↦ ?_)
  unfold nullQuadratic
  split
  · exact M.weighted_raw_quadratic i j
  · rw [lpNorm_zero]
    exact ht

theorem Model.support_linear_norm :
    lpNorm (pairAverage M.supportLinear) 2 M.P ≤ 2 * b.rawFirst * (s / (n : ℝ) * M.V) := by
  have ht := mul_nonneg b.rawFirst_nonneg M.target_pos.le
  have hn := M.n_pos
  let : NeZero n := ⟨by have := M.three_le; omega⟩
  have he := lpNorm_pairAverage_sparse (fun i j ↦ M.units.mat i j)
    M.memLp_supportLinear one_le_two M.sparse (fun i j hij ↦ by simp [supportLinear, hij]) ht
    (fun i j ↦ by
      unfold supportLinear
      split
      · rw [lpNorm_zero]
        exact ht
      · exact M.weighted_raw_linear i j)
  rw [Fintype.card_fin] at he
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast M.sparsity_pos
  exact he.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith : (s : ℝ) + 1 ≤ 2 * s) ht) hn.le).trans_eq (by ring))

/-- Part (i) of `lem: conditional mean residualization aggregates`. -/
theorem Model.mean_scale_norm (hd : 1 ≤ d) (δ : ℝ) :
    |M.β δ| * lpNorm (pairAverage M.meanScale) 2 M.P ≤
      32 * b.rawSecond * (M.V ^ 2 * √d) + 64 * b.rawFirst * (M.V * (s * √d / n)) := by
  rw [M.mean_scale_decomposition]
  have ht := (lpNorm_sub_le (memLp_pairAverage M.memLp_nullQuadratic) one_le_two).trans
    (add_le_add M.null_quadratic_norm M.support_linear_norm)
  exact (mul_le_mul (M.beta_bound hd δ) ht lpNorm_nonneg (by positivity)).trans_eq (by ring)

end TMO
