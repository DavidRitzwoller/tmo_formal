/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.PairSums.SparseCrossRate
public import ELU.Algebra.FiniteSums.QuadCancellation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repeated completions of a fixed cross position
-/

@[expose] public section
open Finset
open ELU
namespace TMO

variable {I : Type*} [Fintype I] {w : I → I → ℝ} {B : ℝ}

/-- For a fixed distinct pair the other two labels must realize
one of the five remaining equalities. -/
theorem repeated_completion_count {i k : I} (hik : i ≠ k) :
    (∑ j, ∑ l, excludedPair 0 i j k l) ≤ 5 * (Fintype.card I : ℝ) := by
  classical
  refine (sum_le_sum fun j _ ↦ sum_le_sum fun l _ ↦ excludedPair_le 0 hik j l).trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    sum_sameLabel, Pi.zero_apply, entrySupport, ite_true, add_zero]
  linarith

theorem repeated_position_sum (hw : ∀ i k, 0 ≤ w i k) (hz : ∀ i, w i i = 0) :
    quadAverage (fun i j k l ↦ excludedPair 0 i j k l * w i k) ≤
      5 * Fintype.card I * (∑ i, ∑ k, w i k) / (Fintype.card I : ℝ) ^ 4 := by
  unfold quadAverage
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_le_sum fun k _ ↦ ?_
  by_cases hik : i = k
  · subst k
    simp [hz]
  simp only [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (repeated_completion_count hik) (hw i k)

variable [DecidableEq I]

theorem repeated_cross_average [Nonempty I] (hw : ∀ i k, 0 ≤ w i k)
    (hB : (∑ i, ∑ k, w i k) ≤ (Fintype.card I : ℝ) ^ 2 * B) :
    quadAverage (fun i j k l ↦ excludedPair 0 i j k l * quadCross (offWeight w) i j k l) ≤
      20 * B / Fintype.card I := by
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  rw [quadAverage_cross_weighted _ _ (excludedPair_left (by intros; rfl))
    (excludedPair_right (by intros; rfl))]
  refine (mul_le_mul_of_nonneg_left
    (repeated_position_sum (offWeight_nonneg hw) (offWeight_diag _)) (by norm_num : (0 : ℝ) ≤ 4)
    ).trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((sum_offWeight_le hw).trans hB) (by positivity))
      (by positivity)) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  field_simp
  ring

end TMO
