/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.PairSums.SparseCompletion
public import ELU.Algebra.FiniteSums.QuadCross
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Summing cross weights over excluded completions
-/

@[expose] public section
open Finset
open ELU
namespace TMO

variable {I : Type*} [Fintype I] [DecidableEq I]
  {s : ℕ} {a w : I → I → ℝ} {p : I → I → I → I → Prop} {f : I → I → I → I → ℝ}

theorem excluded_single_sum (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s)
    (hw : ∀ i k, 0 ≤ w i k) (hz : ∀ i, w i i = 0) :
    quadAverage (fun i j k l ↦ excludedPair a i j k l * w i k) ≤
      (5 * Fintype.card I + 2 * Fintype.card I * (s + 1 : ℝ)) *
        (∑ i, ∑ k, w i k) / (Fintype.card I : ℝ) ^ 4 := by
  unfold quadAverage
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  refine sum_le_sum fun k _ ↦ ?_
  by_cases hik : i = k
  · subst k
    simp [hz]
  simp only [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (excluded_completion_count a hs hik) (hw i k)

theorem excluded_cross_sum (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s)
    (ha : ∀ i j, a i j = a j i) (hw : ∀ i k, 0 ≤ w i k) (hz : ∀ i, w i i = 0) :
    quadAverage (fun i j k l ↦ excludedPair a i j k l * quadCross w i j k l) ≤
      4 * (5 * Fintype.card I + 2 * Fintype.card I * (s + 1 : ℝ)) *
        (∑ i, ∑ k, w i k) / (Fintype.card I : ℝ) ^ 4 := by
  rw [quadAverage_cross_weighted w _ (excludedPair_left ha) (excludedPair_right ha)]
  exact (mul_le_mul_of_nonneg_left (excluded_single_sum hs hw hz)
    (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

theorem quadPart_excluded_bound (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s)
    (ha : ∀ i j, a i j = a j i) (hw : ∀ i k, 0 ≤ w i k) (hz : ∀ i, w i i = 0)
    (hp : ∀ i j k l, p i j k l → ¬ disjointZeros a i j k l)
    (hf : ∀ i j k l, p i j k l → |f i j k l| ≤ quadCross w i j k l) :
    |quadPart p f| ≤ 4 * (5 * Fintype.card I + 2 * Fintype.card I * (s + 1 : ℝ)) *
      (∑ i, ∑ k, w i k) / (Fintype.card I : ℝ) ^ 4 := by
  classical
  refine le_trans (abs_quadAverage_le ?_) (excluded_cross_sum hs ha hw hz)
  intro i j k l
  by_cases ht : p i j k l
  · rw [ite_eq_left ht, excludedPair, ite_eq_right (hp i j k l ht), one_mul]
    exact hf i j k l ht
  · rw [ite_eq_right ht, abs_zero]
    exact mul_nonneg (excludedPair_nonneg _ _ _ _ _) (quadCross_nonneg hw _ _ _ _)

end TMO
