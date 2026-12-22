/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.EqualPairContribution
public import ELU.Probability.Gaussian.Comparison.GramCovarianceContraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selection covariance with one diagonal pair
-/

@[expose] public section
open MeasureTheory Real ELU Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Display `eq: repeated index diagonal pointwise contraction`. -/
theorem Model.diagonal_Ψ (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (i k l : Fin n)
    (ha : (pairBlock A i i k l).IsHermitian)
    (hl : ∀ x : pairRows i i k l → ℝ, b.c / 4 * (∑ a, x a ^ 2) ≤
      ∑ a, ∑ u, x a * pairBlock A i i k l a u * x u) :
    |M.Ψ A δ i i k l| ≤ ((A i k ^ 2 + A i l ^ 2) / (b.c / 4) ^ 2) *
      √(M.H δ (ψ A k l) (ρ A k l)) := by
  have hc : 0 < b.c / 4 := div_pos b.lower (by norm_num)
  exact weightedGramCov_diagonal (posDef_of_quadratic_lower ha hc hl) hc hl M.θ δ
    ⟨i, by simp [pairRows]⟩ ⟨k, by simp [pairRows]⟩ ⟨l, by simp [pairRows]⟩

theorem Model.centered_diagonal_Ψ (h : VarianceRegime M) (δ : ℝ) (i k l : Fin n) :
    |M.Ψ M.centeredCov δ i i k l| ≤
      ((M.centeredCov i k ^ 2 + M.centeredCov i l ^ 2) / (b.c / 4) ^ 2) *
        √(M.H δ (ψ M.centeredCov k l) (ρ M.centeredCov k l)) := by
  apply M.diagonal_Ψ _ _ _ _ _ (M.centered_psd.1.submatrix _)
  intro x
  refine le_trans ?_ (M.pairBlock_centered_lower h i i k l x)
  exact mul_le_mul_of_nonneg_right (by linarith [b.lower]) (by positivity)

theorem Model.clipped_diagonal_Ψ (h : VarianceRegime M) (δ : ℝ) (i k l : Fin n) (Y : Data n d) :
    |M.Ψ (M.clippedCov Y) δ i i k l| ≤
      (((M.clippedCov Y) i k ^ 2 + (M.clippedCov Y) i l ^ 2) / (b.c / 4) ^ 2) *
        √(M.H δ (ψ (M.clippedCov Y) k l) (ρ (M.clippedCov Y) k l)) := by
  apply M.diagonal_Ψ _ _ _ _ _ ((M.clipped_hermitian Y).submatrix _)
  simpa only [sub_self, zero_smul, one_smul, zero_add] using
    M.clipped_path_lower h Y i i k l (t := 1) ⟨zero_le_one, le_rfl⟩

end TMO
