/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.PairSums.InteractionAverage
public import TMO.Regret.FeasibleTransfer.FourRows.Sums.RepeatedCompletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Averaging within-pair and cross-pair products
-/

@[expose] public section
open Finset
open ELU
namespace TMO

variable {I : Type*} {w : I → I → ℝ} {B : ℝ}

noncomputable def quadWithin (w : I → I → ℝ) (i j k l : I) := w i j + w k l

theorem quadWithin_nonneg (hw : ∀ i j, 0 ≤ w i j) (i j k l : I) :
    0 ≤ quadWithin w i j k l := add_nonneg (hw i j) (hw k l)

variable [Fintype I]

theorem quadAverage_swap_middle (f : I → I → I → I → ℝ) :
    quadAverage (fun i j k l ↦ f i k j l) = quadAverage f := by
  unfold quadAverage
  congr 1
  exact sum_congr rfl fun _ _ ↦ sum_comm

theorem row_total_sum (hr : ∀ i, (∑ k, w i k) ≤ Fintype.card I * B) :
    (∑ i, ∑ k, w i k) ≤ (Fintype.card I : ℝ) ^ 2 * B := by
  refine (sum_le_sum fun i _ ↦ hr i).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, sq, mul_assoc]

variable [Nonempty I]

theorem quadAverage_first_pair (w : I → I → ℝ) :
    quadAverage (fun i j _ _ ↦ w i j) =
      (∑ i, ∑ j, w i j) / (Fintype.card I : ℝ) ^ 2 := by
  have h : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  simp only [quadAverage, sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

theorem quadAverage_within (hr : ∀ i, (∑ k, w i k) ≤ Fintype.card I * B) :
    quadAverage (quadWithin w) ≤ 2 * B := by
  have h : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have h1 : quadAverage (fun i j _ _ ↦ w i j) ≤ B := by
    rw [quadAverage_first_pair, div_le_iff₀ (by positivity), mul_comm]
    exact row_total_sum hr
  have h2 := quadAverage_swap_pairs (fun i j _ _ ↦ w i j)
  unfold quadWithin
  rw [quadAverage_add, h2, two_mul]
  exact add_le_add h1 h1

theorem quadAverage_cross_le (hr : ∀ i, (∑ k, w i k) ≤ Fintype.card I * B) :
    quadAverage (quadCross w) ≤ 4 * B := by
  have h : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  rw [quadAverage_cross, div_le_iff₀ (by positivity)]
  linarith only [row_total_sum hr]

theorem quadAverage_within_cross (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (hr : ∀ i, (∑ k, w i k) ≤ Fintype.card I * B) :
    quadAverage (fun i j k l ↦ quadWithin w i j k l * quadCross w i j k l) ≤ 8 * B ^ 2 := by
  have h1 : quadAverage (fun i j k _ ↦ w i j * w i k) ≤ B ^ 2 := by
    rw [← quadAverage_swap_right, ← quadAverage_swap_middle]
    exact quadAverage_two_rows hw hr (fun i _ ↦ i) (fun i _ ↦ i)
  have h2 : quadAverage (fun i _ k l ↦ w k l * w i k) ≤ B ^ 2 := by
    rw [← quadAverage_swap_pairs]
    convert h1 using 2
    funext i j k l
    rw [hs k i]
  rw [quadAverage_cross_weighted w (quadWithin w)
    (fun i j _ _ ↦ by unfold quadWithin; rw [hs j i])
    (fun _ _ k l ↦ by unfold quadWithin; rw [hs l k])]
  simp only [quadWithin, add_mul, quadAverage_add]
  linarith only [h1,h2]

end TMO
