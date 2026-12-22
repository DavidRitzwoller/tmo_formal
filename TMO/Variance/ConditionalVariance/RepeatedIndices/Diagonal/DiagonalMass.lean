/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.EqualPairContribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probability of the second event in a diagonal pair
-/

@[expose] public section
open ELU MeasureTheory Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η δ : ℝ} (M : Model b n d s)

/-- The second pair can be null even when the first is diagonal. -/
theorem Model.null_second_mass (h : VarianceRegime M) (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η)
    (i j k l : Fin n) (hn : M.units.mat k l = 0) (Y : Data n d)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hd : ∀ a u : pairRows i j k l,
      |A a u - M.centeredCov a u| ≤ M.blockDelta i j k l Y) :
    M.H δ (ψ A k l) (ρ A k l) ≤
      3 * exp 1 ^ 2 * M.V ^ η * exp (32 * M.level * M.blockDelta i j k l Y) := by
  have he (a u : pairRows i j k l) : |A a u - M.units.mat a u| ≤
      M.D + M.blockDelta i j k l Y := by
    rw [add_comm]
    exact (abs_sub_le _ (M.centeredCov a u) _).trans (add_le_add (hd a u) (M.centered_error a u))
  let a : pairRows i j k l := ⟨k, by simp [pairRows]⟩
  let u : pairRows i j k l := ⟨l, by simp [pairRows]⟩
  refine M.null_block_mass h h1 hδ (M.blockDelta_le i j k l Y) ?_ ?_ ?_
  · simpa only [a, M.units.diagonal] using he a a
  · simpa only [u, M.units.diagonal] using he u u
  · simpa only [a, u, hn, sub_zero] using he a u

theorem Model.block_exp_one (h : VarianceRegime M) (i j k l : Fin n) (Y : Data n d) :
    1 ≤ exp (32 * M.level * M.blockDelta i j k l Y) := by
  have hl : 0 ≤ M.level := zero_le_one.trans (M.level_one h.log)
  have := M.blockDelta_nonneg i j k l Y
  exact Real.one_le_exp_iff.mpr (by positivity)

theorem Model.null_second_sqrt (h : VarianceRegime M) (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η)
    (i j k l : Fin n) (hn : M.units.mat k l = 0) (Y : Data n d)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hd : ∀ a u : pairRows i j k l,
      |A a u - M.centeredCov a u| ≤ M.blockDelta i j k l Y) :
    √(M.H δ (ψ A k l) (ρ A k l)) ≤
      √(3 * exp 1 ^ 2) * √(M.V ^ η) * exp (32 * M.level * M.blockDelta i j k l Y) := by
  have := M.target_pos
  refine (Real.sqrt_le_sqrt (M.null_second_mass h h1 hδ i j k l hn Y A hd)).trans ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (sqrt_le_self_iff.mpr (.inr (M.block_exp_one h i j k l Y))) (by positivity)

end TMO
