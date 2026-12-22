/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.TripleLinear
public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.WeightedBlockSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The three-row Taylor remainder when all three correlations vanish

Displays `eq: repeated index null three row probability bounds` and
`eq: repeated index null three row endpoint expansion`. The same
logarithmic cutoff and probability envelope work for both paths.
-/

@[expose] public section
open ELU MeasureTheory Real Matrix Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {η δ : ℝ}

theorem Model.triple_remainder (h : VarianceRegime M) (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η)
    (i j k : Fin n) (hij : M.units.mat i j = 0) (hik : M.units.mat i k = 0)
    (hjk : M.units.mat j k = 0) (Y : Data n d) :
    |M.clippedChange δ i j i k Y - M.tripleLinear δ i j k Y| ≤
      748 * (4 * (3 * (M.D + M.blockDelta i j i k Y))) ^ 2 *
        quadraticLevel (d * 3) (log M.V⁻¹) ^ 2 *
        (3 * exp 1 ^ 2 * M.V ^ η * exp (32 * M.level * M.blockDelta i j i k Y)) := by
  have hc := (M.clipped_posDef h Y i j i k).posSemidef
  have hm : (pairBlock M.centeredCov i j i k).PosSemidef := M.centered_psd.submatrix _
  have hn := M.null_triple_identity i j k hij hik hjk
  have hp := M.null_triple_near i j k Y hn (M.clippedCov Y) (M.le_blockDelta i j i k Y)
  have hp' := M.null_triple_near i j k Y hn M.centeredCov (fun _ _ ↦ by
    rw [sub_self, abs_zero]
    exact M.blockDelta_nonneg _ _ _ _ _)
  have ht := weightedGramCov_linear_change (w := M.θ) (δ := δ)
    (i := (0 : Fin 3)) (j := 1) 0 2 (by decide)
    (hc.submatrix (tripleLabels i j k)).isHermitian
    (hm.submatrix (tripleLabels i j k)).isHermitian
    (add_nonneg M.D_pos.le (M.blockDelta_nonneg _ _ _ _ _)) (M.triple_radius h i j k Y)
    hp hp' h.log (M.block_floor h h1 i j i k Y)
    (fun _ _ _ hu hv hw ↦ M.null_block_mass h h1 hδ (M.blockDelta_le i j i k Y) hu hv hw)
  rw [clippedChange, M.Ψ_triple _ _ _ _ _ hc, M.Ψ_triple _ _ _ _ _ hm]
  rw [Fin.sum_univ_three, Fintype.card_fin, Nat.cast_ofNat] at ht
  exact ht

noncomputable def Model.tripleFactor (η : ℝ) : ℝ :=
  748 * 12 ^ 2 * 2 * quadraticLevel (d * 3) (log M.V⁻¹) ^ 2 * (3 * exp 1 ^ 2 * M.V ^ η)

theorem Model.tripleFactor_nonneg (η : ℝ) : 0 ≤ M.tripleFactor η := by
  have := M.target_pos
  unfold tripleFactor
  positivity

theorem Model.tripleEffect_error (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) (i j k : Fin n) (hij : M.units.mat i j = 0)
    (hik : M.units.mat i k = 0) (hjk : M.units.mat j k = 0) :
    |M.clippedTerm δ i j i k - M.tripleEffect δ i j k| ≤
      M.tripleFactor η * (b.blockSumConstant * (M.D ^ 2 + M.V ^ 2)) := by
  obtain ⟨hi,hb⟩ := M.block_weighted_exp_sum h i j i k (sq_nonneg M.D)
  rw [clippedTerm, tripleEffect, ← integral_sub (M.integrable_clippedChange h δ i j i k)
    (M.integrable_tripleLinear δ i j k)]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
    (hi.const_mul (M.tripleFactor η)) ?_).trans ?_
  · filter_upwards with Y
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left (M.triple_remainder h h1 hδ i j k hij hik hjk Y)
      (abs_nonneg _)).trans ?_
    have hv := M.target_pos
    have ht : (M.D + M.blockDelta i j i k Y) ^ 2 ≤
        2 * (M.D ^ 2 + M.blockDelta i j i k Y ^ 2) := by
      nlinarith only [sq_nonneg (M.D - M.blockDelta i j i k Y)]
    have ha := mul_le_mul_of_nonneg_left ht (show 0 ≤ |primaryFourth i j i k Y| *
      (748 * 12 ^ 2 * quadraticLevel (d * 3) (log M.V⁻¹) ^ 2 *
        (3 * exp 1 ^ 2 * M.V ^ η * exp (32 * M.level * M.blockDelta i j i k Y))) by positivity)
    unfold tripleFactor
    linarith only [ha]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (M.tripleFactor_nonneg η)

end TMO
