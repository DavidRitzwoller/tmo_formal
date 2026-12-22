/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.SharedGramTransfer
public import TMO.Regret.FeasibleTransfer.FourRows.Rectangles.SingleRectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A Gram covariance change depending on two row labels
-/

@[expose] public section
open Matrix
open ELU
namespace TMO

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
  {A P : Matrix I I ℝ} {a t r : ℝ} {i j : I}

noncomputable def gramEntryRectangle (w : Fin d → ℝ) (δ : ℝ) (A P : Matrix I I ℝ)
    (k : Fin 2 × Fin 2) (i j : I) :=
  let E := weightedGramEvent w δ (0 : Fin 2) 1
  entryRectangle E E k ((P * A * Pᵀ) i j) ((P * A) i j) ((A * Pᵀ) i j) (A i j)

theorem abs_rectangle_le_four {x y z u : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hz : |z| ≤ 1) (hu : |u| ≤ 1) : |x - y - (z - u)| ≤ 4 :=
  (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hx hy))
    ((abs_sub _ _).trans (add_le_add hz hu))).trans_eq (by norm_num))

theorem gramDifference_abs (w : Fin d → ℝ) (δ : ℝ) (A P : Matrix I I ℝ) (g : Fin 4 → I) :
    |gramDifference w δ A P g| ≤ 4 :=
  abs_rectangle_le_four (abs_weightedGramCov_le_one ..) (abs_weightedGramCov_le_one ..)
    (abs_weightedGramCov_le_one ..) (abs_weightedGramCov_le_one ..)

omit [DecidableEq I] in
theorem gramEntryRectangle_abs (w : Fin d → ℝ) (δ : ℝ) (A P : Matrix I I ℝ)
    (k : Fin 2 × Fin 2) (i j : I) : |gramEntryRectangle w δ A P k i j| ≤ 4 := by
  have h (x : ℝ) : |entryCov (weightedGramEvent w δ 0 1) (weightedGramEvent w δ 0 1) k x| ≤ 1 :=
    abs_weightedGramCov_le_one w δ (pairedCov 1 1 (Matrix.single k.1 k.2 x))
      (.inl 0) (.inl 1) (.inr 0) (.inr 1)
  exact abs_rectangle_le_four (h _) (h _) (h _) (h _)

theorem gramEntryRectangle_bound (s : PairScale a t (3 * r)) (hu : |A i j| ≤ 1 - 4 * a)
    (h : RemovalBound A P i j r) (w : Fin d → ℝ) (δ : ℝ) (k : Fin 2 × Fin 2) :
    |gramEntryRectangle w δ A P k i j| ≤ 216 * crossConstant a t * (|A i j| * r + r ^ 2) := by
  have hy := TMO.RemovalBound.selected h (R := P) (S := 1) (.inl rfl) (.inr rfl)
  have hz := TMO.RemovalBound.selected h (R := 1) (S := P) (.inr rfl) (.inl rfl)
  rw [transpose_one, Matrix.mul_one] at hy
  rw [Matrix.one_mul] at hz
  have hm := measurableSet_weightedGramEvent w δ (0 : Fin 2) 1
  have hx := entryRectangle_bound s hu h.fitted hy hz k hm hm
    (rowSignInvariant_weightedGramEvent _ _ _ _)
  have hr : 0 ≤ r := (abs_nonneg _).trans h.left
  have hc := crossConstant_nonneg a s.ray
  exact hx.trans (by linarith only [mul_nonneg (mul_nonneg hc (abs_nonneg (A i j))) hr])

end TMO
