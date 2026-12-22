/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.PairSums.QuadInteraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Average interaction bound from one row-sum envelope
-/

@[expose] public section
open Finset
open ELU
namespace TMO

variable {I : Type*} [Fintype I] {w : I → I → ℝ} {B : ℝ}

theorem quadAverage_scale (a : ℝ) (f : I → I → I → I → ℝ) :
    quadAverage (fun i j k l ↦ a * f i j k l) = a * quadAverage f := by
  simp only [quadAverage, ← Finset.mul_sum, mul_div_assoc]

theorem two_row_weight_sum (hw : ∀ i k, 0 ≤ w i k)
    (hr : ∀ i, (∑ k, w i k) ≤ Fintype.card I * B) (i j : I) :
    (∑ k, ∑ l, w i k * w j l) ≤ (Fintype.card I * B) ^ 2 := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hu : 0 ≤ ∑ k, w i k := sum_nonneg fun _ _ ↦ hw i _
  exact mul_le_mul (hr i) (hr j) (sum_nonneg fun _ _ ↦ hw j _) (hu.trans (hr i))

theorem quadAverage_two_rows [Nonempty I] (hw : ∀ i k, 0 ≤ w i k)
    (hr : ∀ i, (∑ k, w i k) ≤ Fintype.card I * B) (u v : I → I → I) :
    quadAverage (fun i j k l ↦ w (u i j) k * w (v i j) l) ≤ B ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  unfold quadAverage
  refine (div_le_div_of_nonneg_right
    (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ two_row_weight_sum hw hr (u i j) (v i j))
    (by positivity : 0 ≤ (Fintype.card I : ℝ) ^ 4)).trans_eq ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem quadAverage_interaction [Nonempty I] (hw : ∀ i k, 0 ≤ w i k)
    (hs : ∀ i k, w i k = w k i) (hr : ∀ i, (∑ k, w i k) ≤ Fintype.card I * B) :
    quadAverage (quadInteraction w) ≤ 12 * B ^ 2 := by
  have h1 : quadAverage (fun i _ k l ↦ w i k * w i l) ≤ B ^ 2 :=
    quadAverage_two_rows hw hr (fun i _ ↦ i) (fun i _ ↦ i)
  have h2 : quadAverage (fun _ j k l ↦ w j k * w j l) ≤ B ^ 2 :=
    quadAverage_two_rows hw hr (fun _ j ↦ j) (fun _ j ↦ j)
  have h3 : quadAverage (fun i j k _ ↦ w i k * w j k) ≤ B ^ 2 := by
    rw [← quadAverage_swap_pairs]
    convert h1 using 2
    funext i j k l
    rw [hs k i, hs l i]
  have h4 : quadAverage (fun i j _ l ↦ w i l * w j l) ≤ B ^ 2 := by
    rw [← quadAverage_swap_pairs]
    convert h2 using 2
    funext i j k l
    rw [hs k j, hs l j]
  have h5 : quadAverage (fun i j k l ↦ w i k * w j l) ≤ B ^ 2 :=
    quadAverage_two_rows hw hr (fun i _ ↦ i) (fun _ j ↦ j)
  have h6 : quadAverage (fun i j k l ↦ w i l * w j k) ≤ B ^ 2 := by
    rw [← quadAverage_swap_right]
    exact h5
  unfold quadInteraction
  rw [quadAverage_scale]
  simp only [quadAverage_add]
  linarith only [h1,h2,h3,h4,h5,h6]

end TMO
