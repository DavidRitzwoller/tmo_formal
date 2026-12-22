/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalAggregate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rate for quadruples containing a diagonal pair
-/

@[expose] public section
open ELU MeasureTheory Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η δ : ℝ} (M : Model b n d s)

noncomputable def Bounds.diagonalRowConstant (b : Bounds) : ℝ :=
  b.diagonalPairConstant * (2 * b.C ^ 4 + b.C) * 2 +
    b.clippedComparisonConstant * (4 * b.C) + b.diagonalNullConstant * b.C ^ 2

theorem Bounds.diagonalRowConstant_nonneg (b : Bounds) : 0 ≤ b.diagonalRowConstant := by
  have := b.diagonalPairConstant_nonneg
  have := b.clippedComparisonConstant_pos
  have := b.diagonalNullConstant_nonneg
  have := b.upper
  unfold diagonalRowConstant
  positivity

theorem Model.diagonal_row_rate (h : VarianceRegime M) (h0 : 0 ≤ η) :
    b.diagonalPairConstant *
        ((2 * (b.C ^ 3 * (n * M.V)) + n * M.V ^ 2) * (s + 1 : ℝ)) +
      (b.clippedComparisonConstant * √d * M.V) * (2 * n * (s + 1 : ℝ)) +
      (n : ℝ) ^ 2 * (b.diagonalNullConstant * M.V ^ 2 * √(M.V ^ η)) ≤
        b.diagonalRowConstant * (s * √d) := by
  have hs : 1 ≤ (s : ℝ) := by exact_mod_cast M.sparsity_pos
  have hd : 1 ≤ √d := Real.one_le_sqrt.mpr (by exact_mod_cast h.outcomes)
  have hc := b.upper
  have hp := M.target_pos
  have ht := M.n_mul_target_le
  have hw : (s : ℝ) + 1 ≤ 2 * s := by linarith
  have hz : 1 ≤ s * √d := one_le_mul_of_one_le_of_one_le hs hd
  have hu : √(M.V ^ η) ≤ 1 :=
    Real.sqrt_le_one.mpr (Real.rpow_le_one hp.le h.smallTarget h0)
  have hb := b.diagonalPairConstant_nonneg
  have hq := b.clippedComparisonConstant_pos
  have hr := b.diagonalNullConstant_nonneg
  unfold Bounds.diagonalRowConstant
  rw [add_mul _ _ ((s : ℝ) * √d), add_mul _ _ ((s : ℝ) * √d)]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have hv : n * M.V ^ 2 ≤ b.C := by
      rw [sq, ← mul_assoc]
      exact (mul_le_of_le_one_right M.unitScale_pos.le h.smallTarget).trans ht
    have hv' : b.C ^ 3 * (n * M.V) ≤ b.C ^ 4 := by
      rw [pow_succ b.C 3]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    have hw' : (s : ℝ) + 1 ≤ 2 * (s * √d) :=
      hw.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (Nat.cast_nonneg s) hd) (by norm_num))
    rw [mul_assoc _ 2, mul_assoc b.diagonalPairConstant]
    gcongr
  · calc
      _ = b.clippedComparisonConstant * √d * 2 * (n * M.V) * (s + 1 : ℝ) := by ring
      _ ≤ b.clippedComparisonConstant * √d * 2 * b.C * (2 * s) := by gcongr
      _ = _ := by ring
  · calc
      _ = b.diagonalNullConstant * (n * M.V) ^ 2 * √(M.V ^ η) := by ring
      _ ≤ _ := by have hle := hu.trans hz; gcongr

/-- Display `eq: repeated index diagonal pair bound`. -/
theorem Model.diagonal_pair_bound (h : VarianceRegime M) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    |quadPart (fun i j k l ↦ i = j ∨ k = l) (M.clippedTerm δ)| ≤
      2 * (M.V / b.c) ^ 2 * (b.diagonalRowConstant * (s * √d / n)) := by
  have hn := M.n_pos
  have hc := b.lower
  have hb := b.diagonalRowConstant_nonneg
  have hi : 1 / (n : ℝ) ≤ M.V / b.c := by
    rw [le_div_iff₀ hc, one_div, inv_mul_eq_div]
    exact M.target_bounds.1
  refine (M.diagonal_three_cases h h1 hδ).trans ?_
  calc
    _ ≤ 2 * (n * (b.diagonalRowConstant * (s * √d))) / (n : ℝ) ^ 4 := by
      have ht := M.diagonal_row_rate h h0
      gcongr
    _ = 2 * (1 / (n : ℝ)) ^ 2 * (b.diagonalRowConstant * (s * √d / n)) := by
      field_simp
    _ ≤ _ := by gcongr

end TMO
