/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.PairSums.ExcludedCross
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized cross sums on the complement of disjoint zero pairs
-/

@[expose] public section
open Finset
open ELU
namespace TMO

variable {I : Type*} [DecidableEq I] {w : I → I → ℝ}

/-- Retain the weights of the edges between distinct labels. -/
noncomputable def offWeight (w : I → I → ℝ) (i k : I) : ℝ := if i = k then 0 else w i k

theorem offWeight_nonneg (hw : ∀ i k, 0 ≤ w i k) (i k : I) : 0 ≤ offWeight w i k := by
  unfold offWeight
  split
  · exact le_rfl
  · exact hw i k

theorem offWeight_diag (w : I → I → ℝ) (i : I) : offWeight w i i = 0 := by
  simp [offWeight]

theorem quadCross_offWeight (w : I → I → ℝ) {i j k l : I} (hd : fourDistinct i j k l) :
    quadCross (offWeight w) i j k l = quadCross w i j k l := by
  obtain ⟨_,_,hik,hil,hjk,hjl⟩ := hd
  simp [quadCross, offWeight, hik, hil, hjk, hjl]

variable [Fintype I] {s : ℕ} {B : ℝ}
  {a : I → I → ℝ} {p : I → I → I → I → Prop} {f : I → I → I → I → ℝ}

theorem sum_offWeight_le (hw : ∀ i k, 0 ≤ w i k) :
    (∑ i, ∑ k, offWeight w i k) ≤ ∑ i, ∑ k, w i k := by
  refine sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦ ?_
  unfold offWeight
  split
  · exact hw i k
  · exact le_rfl

theorem quadPart_excluded_rate [Nonempty I] (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s)
    (ha : ∀ i j, a i j = a j i) (hs1 : 1 ≤ s)
    (hw : ∀ i k, 0 ≤ w i k) (hB : (∑ i, ∑ k, w i k) ≤ (Fintype.card I : ℝ) ^ 2 * B)
    (hp : ∀ i j k l, p i j k l → ¬ disjointZeros a i j k l)
    (hf : ∀ i j k l, p i j k l → |f i j k l| ≤ quadCross (offWeight w) i j k l) :
    |quadPart p f| ≤ 36 * B * s / Fintype.card I := by
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have he : 5 * Fintype.card I + 2 * Fintype.card I * (s + 1 : ℝ) ≤
      9 * Fintype.card I * s := by
    linarith only [mul_le_mul_of_nonneg_left h1 hn.le]
  refine (quadPart_excluded_bound hs ha (offWeight_nonneg hw) (offWeight_diag _) hp hf).trans ?_
  calc
    _ ≤ 4 * (9 * Fintype.card I * s) * ((Fintype.card I : ℝ) ^ 2 * B) /
        (Fintype.card I : ℝ) ^ 4 := by
      exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
        ((sum_offWeight_le hw).trans hB) (sum_nonneg fun _ _ ↦
          sum_nonneg fun _ _ ↦ offWeight_nonneg hw _ _) (by positivity)) (by positivity)
    _ = _ := by field_simp; ring

theorem quadPart_disjoint_rate [Nonempty I] (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s)
    (ha : ∀ i j, a i j = a j i) (hs1 : 1 ≤ s)
    (hw : ∀ i k, 0 ≤ w i k) (hB : (∑ i, ∑ k, w i k) ≤ (Fintype.card I : ℝ) ^ 2 * B)
    (hz : quadAverage f = 0)
    (hf : ∀ i j k l, ¬disjointZeros a i j k l → |f i j k l| ≤ quadCross (offWeight w) i j k l) :
    |quadPart (disjointZeros a) f| ≤ 36 * B * s / Fintype.card I := by
  have ht := quadPart_compl (disjointZeros a) f
  rw [hz] at ht
  rw [eq_neg_of_add_eq_zero_left ht, abs_neg]
  exact quadPart_excluded_rate hs ha hs1 hw hB (fun _ _ _ _ h ↦ h) hf

end TMO
