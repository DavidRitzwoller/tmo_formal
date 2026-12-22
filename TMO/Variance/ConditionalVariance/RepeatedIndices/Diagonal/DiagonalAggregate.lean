/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalTerm
public import TMO.Variance.ConditionalVariance.Clipping.ClippedComparison
public import ELU.Algebra.Matrices.SpectralBounds
public import TMO.Shared.PairSums.SparseTriple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing over the other pair when one row is repeated
-/

@[expose] public section
open ELU MeasureTheory Real Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η δ : ℝ} (M : Model b n d s)

theorem Model.n_mul_target_le : (n : ℝ) * M.V ≤ b.C := by
  rw [mul_comm]
  exact (le_div_iff₀ M.n_pos).mp M.target_bounds.2

/-- The squared row bound sums to the order in
`eq: repeated index centered frobenius bound`. -/
theorem Model.centered_squared_row (i : Fin n) :
    (∑ k, M.centeredCov i k ^ 2) ≤ b.C ^ 3 * (n * M.V) := by
  have ht (j : Fin n) : |M.centered_psd.1.eigenvalues j| ≤ b.C * (n * M.V) := by
    rw [abs_of_nonneg (M.centered_psd.eigenvalues_nonneg j)]
    exact M.centered_eigenvalue_le j
  refine (row_sum_sq_le M.centered_psd.1 ht i).trans ?_
  have hd := M.unitScale_pos
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left M.n_mul_target_le
      (show 0 ≤ b.C ^ 2 * (n * M.V) by positivity) |>.trans_eq (by ring))

/-- Split the second pair by support, then split unsupported pairs
according to the two cross entries. -/
theorem Model.diagonal_three_cases (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    |quadPart (fun i j k l ↦ i = j ∨ k = l) (M.clippedTerm δ)| ≤
      2 * (n * (b.diagonalPairConstant *
        ((2 * (b.C ^ 3 * (n * M.V)) + n * M.V ^ 2) * (s + 1 : ℝ)) +
        (b.clippedComparisonConstant * √d * M.V) * (2 * n * (s + 1 : ℝ)) +
        (n : ℝ) ^ 2 * (b.diagonalNullConstant * M.V ^ 2 * √(M.V ^ η)))) /
          (n : ℝ) ^ 4 := by
  have hp := M.target_pos
  have hq := b.clippedComparisonConstant_pos
  have hr := b.diagonalNullConstant_nonneg
  have ht := quadPart_diagonal_bound (fun i j ↦ M.units.mat i j)
    (fun i j ↦ M.centeredCov i j) (M.clippedTerm δ) M.sparse
    (fun i j ↦ M.units.psd.1.apply j i) (M.clippedTerm_comm δ) M.centered_squared_row
    (sq_nonneg M.V) b.diagonalPairConstant_nonneg
    (show 0 ≤ b.clippedComparisonConstant * √d * M.V by positivity)
    (show 0 ≤ b.diagonalNullConstant * M.V ^ 2 * √(M.V ^ η) by positivity)
    (fun i k l _ ↦ M.diagonal_supported h δ i k l)
    (fun i k l _ _ ↦ M.clippedTerm_comparison h δ i i k l) (M.diagonal_null h h1 hδ)
  rwa [Fintype.card_fin] at ht

end TMO
