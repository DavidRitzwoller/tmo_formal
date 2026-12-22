/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.TripleRemainder
public import TMO.Variance.ConditionalVariance.Clipping.ClippedComparison
import Mathlib.Tactic.Ring

/-!
# Adding the correlated triples and the null three-row remainder
-/

@[expose] public section
open ELU Real MeasureTheory Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {η δ : ℝ}

noncomputable def Bounds.tripleLinearConstant (b : Bounds) : ℝ :=
  216 * (16 * (4 * b.C ^ 2) ^ 2) * b.momentConstant

theorem Bounds.tripleLinearConstant_nonneg (b : Bounds) : 0 ≤ b.tripleLinearConstant := by
  have := b.momentConstant_pos
  unfold tripleLinearConstant
  positivity

theorem Model.tripleEffect_bound (h : VarianceRegime M) (δ : ℝ) (i j k : Fin n) :
    |M.tripleEffect δ i j k| ≤ b.tripleLinearConstant * √d * M.V := by
  have hi := ((M.primaryFourth_moments i j i k).abs.mul (M.blockDelta_moments i j i k)).integrable
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (M.integrable_tripleLinear δ i j k).abs
    (hi.const_mul (216 * √d)) ?_).trans ?_
  · intro Y
    dsimp only
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (M.tripleLinear_bound h δ i j k Y)
      (abs_nonneg _)).trans_eq (by ring)
  rw [integral_const_mul]
  have ht := M.weighted_block i j i k 1
  simp only [pow_one, Nat.cast_one, mul_one] at ht
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by
    unfold Bounds.tripleLinearConstant
    ring)

/-- The unsupported part uses the linear correction on the whole sum.
On its complement bound both the original term and the correction. -/
theorem Model.threeRows_split (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    |quadPart threeRows (M.clippedTerm δ)| ≤
      4 * (3 * (n : ℝ) ^ 2 * (s + 1 : ℝ) *
        (b.clippedComparisonConstant * √d * M.V + b.tripleLinearConstant * √d * M.V) +
        (n : ℝ) ^ 3 * (M.tripleFactor η * (b.blockSumConstant * (M.D ^ 2 + M.V ^ 2)))) /
          (n : ℝ) ^ 4 := by
  have hp := b.clippedComparisonConstant_pos
  have hq := b.tripleLinearConstant_nonneg
  have hr := b.blockSumConstant_nonneg
  have ht := M.tripleFactor_nonneg η
  have hv := M.target_pos
  have hh := sparse_triple_cancellation (fun i j ↦ M.units.mat i j)
    (fun i j k ↦ M.clippedTerm δ i j i k) (M.tripleEffect δ) M.sparse
    (by simp [M.units.diagonal]) (P := b.clippedComparisonConstant * √d * M.V)
    (Q := b.tripleLinearConstant * √d * M.V)
    (R := M.tripleFactor η * (b.blockSumConstant * (M.D ^ 2 + M.V ^ 2)))
    (by positivity) (by positivity) (by positivity)
    (fun i j k ↦ M.clippedTerm_comparison h δ i j i k) (M.tripleEffect_bound h δ)
    (M.tripleEffect_cancel δ) (M.tripleEffect_error h h1 hδ)
  rw [Fintype.card_fin] at hh
  rw [M.threeRows_eq, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 4)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (by positivity)

end TMO
