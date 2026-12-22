/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.EqualPairContribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite covariance comparison after clipping
-/

@[expose] public section
open ELU MeasureTheory Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Display `eq: repeated index diagonal correlated comparison`. This
estimate also applies on three distinct rows with a supported edge. -/
theorem Model.clipped_comparison (h : VarianceRegime M) (δ : ℝ) (i j k l : Fin n)
    (Y : Data n d) :
    |M.clippedChange δ i j k l Y| ≤ (36 / b.c) * √d * M.blockDelta i j k l Y := by
  have hc := b.lower
  have hd := M.blockDelta_nonneg i j k l Y
  have ht : (Fintype.card (pairRows i j k l) : ℝ) * M.blockDelta i j k l Y ≤
      4 * M.blockDelta i j k l Y := by
    refine mul_le_mul_of_nonneg_right ?_ hd
    rw [Fintype.card_coe]
    exact_mod_cast pairRows_card i j k l
  have hs : (Fintype.card (pairRows i j k l) : ℝ) * M.blockDelta i j k l Y < b.c / 2 := by
    have he := (M.blockDelta_le i j k l Y).trans (min_le_left _ _ : b.clipRadius ≤ b.c / 64)
    linarith only [hc,ht,he]
  unfold clippedChange Ψ weightedGramCov
  refine (centeredArrayLaw_eventCov (M.centered_psd.1.submatrix _)
    ((M.clipped_hermitian Y).submatrix _) (M.pairBlock_centered_lower h i j k l)
    hd (M.le_blockDelta i j k l Y) hs (measurableSet_weightedGramEvent _ _ _ _)
    (measurableSet_weightedGramEvent _ _ _ _)).trans ?_
  rw [Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 9 / (2 * (b.c / 2)) * √d)).trans_eq (by ring)

noncomputable def Bounds.clippedComparisonConstant (b : Bounds) : ℝ :=
  36 / b.c * (16 * (4 * b.C ^ 2) ^ 2) * b.momentConstant

theorem Bounds.clippedComparisonConstant_pos (b : Bounds) : 0 < b.clippedComparisonConstant := by
  have := b.lower
  have := b.upper
  have := b.momentConstant_pos
  unfold clippedComparisonConstant
  positivity

theorem Model.clippedTerm_comparison (h : VarianceRegime M) (δ : ℝ) (i j k l : Fin n) :
    |M.clippedTerm δ i j k l| ≤ b.clippedComparisonConstant * √d * M.V := by
  have hc := b.lower
  have hi := ((M.primaryFourth_moments i j k l).abs.mul (M.blockDelta_moments i j k l)).integrable
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (M.integrable_clippedChange h δ i j k l).abs
    (hi.const_mul (36 / b.c * √d)) ?_).trans ?_
  · intro Y
    dsimp only
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (M.clipped_comparison h δ i j k l Y)
      (abs_nonneg _)).trans_eq (by ring)
  rw [integral_const_mul]
  have ht := M.weighted_block i j k l 1
  simp only [pow_one,Nat.cast_one,mul_one] at ht
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by
    unfold Bounds.clippedComparisonConstant
    ring)

end TMO
