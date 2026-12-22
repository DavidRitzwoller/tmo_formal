/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Sums.WithinCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A cubic error with coefficients controlled by row averages
-/

@[expose] public section
open Finset
open ELU
namespace TMO

variable {I : Type*} [DecidableEq I] {w : I → I → ℝ} {B r : ℝ}

/-- The coefficient of the linear displacement. The last term is
the cost of the repeated-label completions. -/
noncomputable def quadLinear (w : I → I → ℝ) (i j k l : I) :=
  quadWithin w i j k l * quadCross w i j k l + quadInteraction w i j k l +
    excludedPair 0 i j k l * quadCross (offWeight w) i j k l

/-- The quadratic displacement has one less correlation factor. -/
noncomputable def quadQuadratic (w : I → I → ℝ) (i j k l : I) :=
  quadWithin w i j k l + quadCross w i j k l +
    excludedPair 0 i j k l * quadCross (offWeight 1) i j k l

noncomputable def quadRemainder (w : I → I → ℝ) (i j k l : I) (r : ℝ) :=
  quadLinear w i j k l * r + quadQuadratic w i j k l * r ^ 2 + r ^ 3

theorem quadLinear_nonneg (hw : ∀ i k, 0 ≤ w i k) (i j k l : I) :
    0 ≤ quadLinear w i j k l :=
  add_nonneg (add_nonneg (mul_nonneg (quadWithin_nonneg hw ..) (quadCross_nonneg hw ..))
    (quadInteraction_nonneg hw ..)) (mul_nonneg (excludedPair_nonneg ..)
      (quadCross_nonneg (offWeight_nonneg hw) ..))

theorem quadQuadratic_nonneg (hw : ∀ i k, 0 ≤ w i k) (i j k l : I) :
    0 ≤ quadQuadratic w i j k l :=
  add_nonneg (add_nonneg (quadWithin_nonneg hw ..) (quadCross_nonneg hw ..))
    (mul_nonneg (excludedPair_nonneg ..) (quadCross_nonneg
      (offWeight_nonneg (fun _ _ ↦ zero_le_one)) ..))

theorem quadRemainder_cube (hw : ∀ i k, 0 ≤ w i k) (i j k l : I) (hr : 0 ≤ r) :
    r ^ 3 ≤ quadRemainder w i j k l r :=
  le_add_of_nonneg_left (add_nonneg (mul_nonneg (quadLinear_nonneg hw ..) hr)
    (mul_nonneg (quadQuadratic_nonneg hw ..) (sq_nonneg _)))

theorem quadRemainder_nonneg (hw : ∀ i k, 0 ≤ w i k) (i j k l : I) (hr : 0 ≤ r) :
    0 ≤ quadRemainder w i j k l r :=
  (pow_nonneg hr _).trans (quadRemainder_cube hw i j k l hr)

variable [Fintype I] [Nonempty I]

theorem quadLinear_average (hw : ∀ i k, 0 ≤ w i k) (hs : ∀ i k, w i k = w k i)
    (hr : ∀ i, (∑ k, w i k) ≤ Fintype.card I * B) (hb : (Fintype.card I : ℝ)⁻¹ ≤ B) :
    quadAverage (quadLinear w) ≤ 40 * B ^ 2 := by
  have hB : 0 ≤ B := le_trans (by positivity) hb
  have h := repeated_cross_average hw (row_total_sum hr)
  rw [div_eq_mul_inv] at h
  unfold quadLinear
  rw [quadAverage_add, quadAverage_add]
  linarith only [quadAverage_within_cross hw hs hr, quadAverage_interaction hw hs hr,
    h, mul_le_mul_of_nonneg_left hb hB]

theorem quadQuadratic_average
    (hr : ∀ i, (∑ k, w i k) ≤ Fintype.card I * B) (hb : (Fintype.card I : ℝ)⁻¹ ≤ B) :
    quadAverage (quadQuadratic w) ≤ 26 * B := by
  have hone : ∀ i : I, (∑ k : I, (1 : I → I → ℝ) i k) ≤ (Fintype.card I : ℝ) * 1 := by
    simp
  have h := repeated_cross_average (w := (1 : I → I → ℝ)) (fun _ _ ↦ zero_le_one)
    (row_total_sum hone)
  rw [div_eq_mul_inv] at h
  unfold quadQuadratic
  rw [quadAverage_add, quadAverage_add]
  linarith only [quadAverage_within hr, quadAverage_cross_le hr, h, hb]

end TMO
