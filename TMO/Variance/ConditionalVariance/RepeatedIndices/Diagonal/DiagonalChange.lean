/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Change of a covariance with one diagonal pair
-/

@[expose] public section
open MeasureTheory Real ELU Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

theorem Model.clipped_diagonal_entry (i k l j : Fin n) (hj : j = k ∨ j = l) (Y : Data n d) :
    M.clippedCov Y i j ^ 2 ≤
      2 * (M.centeredCov i j ^ 2 + M.blockDelta i i k l Y ^ 2) := by
  have ht : |M.clippedCov Y i j - M.centeredCov i j| ≤ M.blockDelta i i k l Y :=
    M.le_blockDelta i i k l Y ⟨i,by simp [pairRows]⟩
      ⟨j,by rcases hj with rfl|rfl <;> simp [pairRows]⟩
  calc
    _ = (M.centeredCov i j + (M.clippedCov Y i j - M.centeredCov i j)) ^ 2 := by ring
    _ ≤ _ := add_sq_le.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (sq_le_sq.mpr (ht.trans (le_abs_self _)))) (by norm_num))

/-- Combine the two pointwise contractions before integrating. The
common marginal bound p may depend on the realized perturbation. -/
theorem Model.diagonal_covariance_change (h : VarianceRegime M) (δ : ℝ) (i k l : Fin n)
    (Y : Data n d) {p : ℝ} (hp : 0 ≤ p)
    (h1 : √(M.H δ (ψ M.centeredCov k l) (ρ M.centeredCov k l)) ≤ p)
    (h2 : √(M.H δ (ψ (M.clippedCov Y) k l) (ρ (M.clippedCov Y) k l)) ≤ p) :
    |M.clippedChange δ i i k l Y| ≤
      4 / (b.c / 4) ^ 2 * (M.centeredCov i k ^ 2 + M.centeredCov i l ^ 2 +
        M.blockDelta i i k l Y ^ 2) * p := by
  have hA := (M.clipped_diagonal_Ψ h δ i k l Y).trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hB := (M.centered_diagonal_Ψ h δ i k l).trans
    (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hC := M.clipped_diagonal_entry i k l k (.inl rfl) Y
  have hD := M.clipped_diagonal_entry i k l l (.inr rfl) Y
  refine (abs_sub _ _).trans ((add_le_add hA hB).trans ?_)
  rw [← add_mul, ← add_div]
  apply mul_le_mul_of_nonneg_right _ hp
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [hC,hD,sq_nonneg (M.centeredCov i k),sq_nonneg (M.centeredCov i l)]

end TMO
