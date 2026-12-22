/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.SupportedPairs.FourRowMoments
public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalAggregate
public import TMO.Bias.Decomposition.BiasAggregation
public import TMO.Shared.PairSums.SparseCrossRate
public import TMO.Shared.PairSums.QuadInteraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weights for the four cross positions in the third class
-/

@[expose] public section
open ELU Real Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {i j k l : Fin n}

/-- Each cross position bears one quarter of the constant second moment
term in the four-row estimate. -/
noncomputable def Model.supportWeight (u v : Fin n) : ℝ :=
  (8 * b.crossFactor * |M.centeredCov u v| +
    b.marginFactor * 4 * M.centeredCov u v ^ 2 * quadraticLevel (d * 2) 1) *
      (b.blockFirst * M.V) + 8 * b.crossFactor * (b.blockSecond * M.V ^ 2)

theorem Model.supportWeight_nonneg (u v : Fin n) : 0 ≤ M.supportWeight u v := by
  have := b.crossFactor_nonneg
  have := b.marginFactor_nonneg
  have := b.blockFirst_nonneg
  have := b.blockSecond_nonneg
  have := M.target_pos
  have := quadraticLevel_pos (d * 2) one_pos
  unfold supportWeight
  positivity

theorem Model.four_cross_size (i j k l : Fin n) :
    crossSize (pairCross M.centeredCov i j k l) =
      quadCross (fun u v ↦ |M.centeredCov u v|) i j k l := by
  rw [quadCross_eq]
  rfl

theorem Model.four_cross_square (i j k l : Fin n) :
    crossSize (pairCross M.centeredCov i j k l) ^ 2 ≤
      4 * quadCross (fun u v ↦ M.centeredCov u v ^ 2) i j k l := by
  rw [quadCross_eq]
  exact crossSize_two_sq _

theorem Model.clippedTerm_cross (h : VarianceRegime M) (hd : fourDistinct i j k l) (δ : ℝ) :
    |M.clippedTerm δ i j k l| ≤ quadCross (offWeight M.supportWeight) i j k l := by
  rw [quadCross_offWeight _ hd]
  have hm := b.marginFactor_nonneg
  have hv := M.target_pos
  have hw := b.blockFirst_nonneg
  have hq := quadraticLevel_pos (d * 2) one_pos
  have ht := mul_le_mul_of_nonneg_left (M.four_cross_square i j k l)
    (show 0 ≤ b.marginFactor * quadraticLevel (d * 2) 1 * (b.blockFirst * M.V) by positivity)
  refine (M.four_row_weighted h hd δ).trans ?_
  unfold fourCoefficient
  rw [M.four_cross_size] at ht ⊢
  unfold quadCross at ht ⊢
  unfold supportWeight
  linarith only [ht]

theorem Model.supportWeight_row (i : Fin n) :
    (∑ k, M.supportWeight i k) ≤ n *
      (((8 * b.crossFactor * (3 * b.C + 1) +
        b.marginFactor * 4 * b.C ^ 3 * quadraticLevel (d * 2) 1) * b.blockFirst +
        8 * b.crossFactor * b.blockSecond) * M.V ^ 2) := by
  have hm := b.marginFactor_nonneg
  have hc := b.crossFactor_nonneg
  have hv := M.target_pos
  have hw := b.blockFirst_nonneg
  have hq := quadraticLevel_pos (d * 2) one_pos
  have h1 := mul_le_mul_of_nonneg_left (M.centered_row_abs i)
    (show 0 ≤ 8 * b.crossFactor * (b.blockFirst * M.V) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (M.centered_squared_row i)
    (show 0 ≤ b.marginFactor * 4 * quadraticLevel (d * 2) 1 * (b.blockFirst * M.V) by positivity)
  simp only [supportWeight, sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [h1,h2]

end TMO
