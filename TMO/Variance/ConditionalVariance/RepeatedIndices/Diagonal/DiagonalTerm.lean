/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalChange
public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalMass
public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.WeightedBlockSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted diagonal terms for supported and null second pairs
-/

@[expose] public section
open MeasureTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η δ p : ℝ} (M : Model b n d s)

noncomputable def Bounds.diagonalPairConstant (b : Bounds) : ℝ :=
  4 / (b.c / 4) ^ 2 * b.blockSumConstant

theorem Bounds.diagonalPairConstant_nonneg (b : Bounds) : 0 ≤ b.diagonalPairConstant :=
  mul_nonneg (by positivity) b.blockSumConstant_nonneg

/-- Integrate the common envelope for the two marginal probabilities. -/
theorem Model.diagonal_term (h : VarianceRegime M) (δ : ℝ) (i k l : Fin n) (hp : 0 ≤ p)
    (ht : ∀ (Y : Data n d) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ a u : pairRows i i k l, |A a u - M.centeredCov a u| ≤ M.blockDelta i i k l Y) →
      √(M.H δ (ψ A k l) (ρ A k l)) ≤ p * exp (32 * M.level * M.blockDelta i i k l Y)) :
    |M.clippedTerm δ i i k l| ≤ b.diagonalPairConstant * p *
      (M.centeredCov i k ^ 2 + M.centeredCov i l ^ 2 + M.V ^ 2) := by
  let a := M.centeredCov i k ^ 2 + M.centeredCov i l ^ 2
  obtain ⟨hi,hb⟩ := M.block_weighted_exp_sum h i i k l (a := a) (by unfold a; positivity)
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (M.integrable_clippedChange h δ i i k l).abs
    (hi.const_mul (4 / (b.c / 4) ^ 2 * p)) ?_).trans ?_
  · intro Y
    dsimp only
    rw [abs_mul]
    have h1 := ht Y M.centeredCov fun _ _ ↦ by
      rw [sub_self, abs_zero]
      exact M.blockDelta_nonneg _ _ _ _ _
    have h2 := ht Y (M.clippedCov Y) (M.le_blockDelta i i k l Y)
    have he := M.diagonal_covariance_change h δ i k l Y (mul_nonneg hp (exp_pos _).le) h1 h2
    exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by unfold a; ring)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by
    unfold Bounds.diagonalPairConstant a
    ring)

/-- Supported pairs use the unit bound for each probability. -/
theorem Model.diagonal_supported (h : VarianceRegime M) (δ : ℝ) (i k l : Fin n) :
    |M.clippedTerm δ i i k l| ≤ b.diagonalPairConstant *
      (M.centeredCov i k ^ 2 + M.centeredCov i l ^ 2 + M.V ^ 2) := by
  have ht := M.diagonal_term h δ i k l zero_le_one (fun Y A _ ↦ by
    rw [one_mul]
    exact (Real.sqrt_le_one.mpr (M.H_range _ _ _).2).trans (M.block_exp_one h i i k l Y))
  rwa [mul_one] at ht

noncomputable def Bounds.diagonalNullConstant (b : Bounds) : ℝ :=
  b.diagonalPairConstant * √(3 * exp 1 ^ 2) * (2 * (2 * b.C + 1) ^ 2 + 1)

theorem Bounds.diagonalNullConstant_nonneg (b : Bounds) : 0 ≤ b.diagonalNullConstant := by
  have := b.diagonalPairConstant_nonneg
  unfold diagonalNullConstant
  positivity

/-- Display `eq: repeated index diagonal null contribution`, with the
factor V raised to half the index written as a square root. -/
theorem Model.diagonal_null (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) (i k l : Fin n)
    (hn : M.units.mat k l = 0) (hik : M.units.mat i k = 0) (hil : M.units.mat i l = 0) :
    |M.clippedTerm δ i i k l| ≤ b.diagonalNullConstant * M.V ^ 2 * √(M.V ^ η) := by
  have he := M.diagonal_term h δ i k l (p := √(3 * exp 1 ^ 2) * √(M.V ^ η))
    (by positivity) (M.null_second_sqrt h h1 hδ i i k l hn)
  have hk := M.centered_error i k
  have hl := M.centered_error i l
  rw [hik, sub_zero] at hk
  rw [hil, sub_zero] at hl
  have h2 := add_le_add (sq_le_sq.mpr (hk.trans (le_abs_self _)))
    (sq_le_sq.mpr (hl.trans (le_abs_self _)))
  have := b.diagonalPairConstant_nonneg
  refine he.trans ((mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl (M.V ^ 2)))
    (by positivity)).trans_eq ?_)
  unfold Bounds.diagonalNullConstant
  ring

end TMO
