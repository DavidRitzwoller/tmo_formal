/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.NullPairs.FourLinearRate
public import TMO.Variance.ConditionalVariance.NullPairs.NullMarginRemainder
import Mathlib.Tactic.Ring

/-!
# Coefficient sums for disjoint pairs

The unrestricted averages bound the restricted sums because the
weights in `eq: feasible class fourth coefficient sums` are nonnegative.
-/

@[expose] public section
open ELU Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

theorem Model.interaction_average :
    quadAverage (fun i j k l ↦ M.interactionWeight i j k l M.V) ≤
      12 * ((3 * b.C + 2) * M.V) ^ 2 := by
  have hn : 0 < n := by have := M.three_le; omega
  let : NeZero n := ⟨hn.ne'⟩
  apply quadAverage_interaction (w := fun i k ↦ |M.centeredCov i k| + M.V)
    (fun _ _ ↦ add_nonneg (abs_nonneg _) M.target_pos.le)
    (fun i k ↦ by rw [M.centered_symm i k])
  intro i
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]
  exact (add_le_add (M.centered_row_abs i) le_rfl).trans_eq (by ring)

theorem Model.square_average :
    quadAverage M.squareWeight ≤ 4 * b.C ^ 3 * M.V := by
  have hn : 0 < n := by have := M.three_le; omega
  let : NeZero n := ⟨hn.ne'⟩
  change quadAverage (quadCross (fun u v ↦ M.centeredCov u v ^ 2)) ≤ _
  rw [quadAverage_cross, Fintype.card_fin, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left M.centered_square_sum (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
    (by ring)

end TMO
