/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.NullPairs.NullEndpoint
public import TMO.Variance.ConditionalVariance.NullPairs.NullInteractionMoments
import Mathlib.Tactic.Ring

/-!
# Integration of the four-row remainder

The linear part is summed separately. Keep the interaction and
squared cross weights outside the two probability bounds.
-/

@[expose] public section
open ELU Real MeasureTheory
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)
  {i j k l : Fin n} {η δ : ℝ}

noncomputable def Model.interactionScale (η : ℝ) : ℝ :=
  4 * b.crossFactor * (3 * exp 1 ^ 2 * M.V ^ η) * b.fourMoment

theorem Model.interactionScale_nonneg (η : ℝ) : 0 ≤ M.interactionScale η := by
  have := b.fourMoment_nonneg
  have := b.crossFactor_nonneg
  have := M.target_pos
  unfold interactionScale
  positivity

noncomputable def Model.marginScale (η : ℝ) : ℝ :=
  b.marginPenalty * quadraticLevel (d * 2) (log M.V⁻¹) ^ 2 *
    (3 * exp 1 ^ 2 * M.V ^ η) * (b.blockSumConstant * (M.D ^ 2 + M.V ^ 2))

theorem Model.marginScale_nonneg (η : ℝ) : 0 ≤ M.marginScale η := by
  have := b.marginPenalty_nonneg
  have := b.blockSumConstant_nonneg
  have := M.target_pos
  unfold marginScale
  positivity

theorem Model.fourEffect_error (h : VarianceRegime M)
    (hd : disjointZeros (fun i j ↦ M.units.mat i j) i j k l)
    (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η) :
    |M.clippedTerm δ i j k l - M.fourEffect δ i j k l| ≤
      M.interactionScale η * M.interactionWeight i j k l M.V +
        M.marginScale η * M.squareWeight i j k l := by
  let K := 4 * b.crossFactor * (3 * exp 1 ^ 2 * M.V ^ η)
  let L := M.fourPenalty i j k l * (3 * exp 1 ^ 2 * M.V ^ η)
  have hv := M.target_pos
  have hK : 0 ≤ K := by have := b.crossFactor_nonneg; unfold K; positivity
  have hL : 0 ≤ L := by have := M.fourPenalty_nonneg i j k l; unfold L; positivity
  obtain ⟨hi,hb⟩ := M.interaction_moments h i j k l
  obtain ⟨hj,hc⟩ := M.block_weighted_exp_sum h i j k l (sq_nonneg M.D)
  rw [clippedTerm, fourEffect, ← integral_sub (M.integrable_clippedChange h δ i j k l)
    (M.integrable_fourLinear δ i j k l)]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
    ((hi.const_mul K).add (hj.const_mul L)) ?_).trans ?_
  · filter_upwards with Y
    rw [← mul_sub, abs_mul, Pi.add_apply]
    refine (mul_le_mul_of_nonneg_left (M.four_remainder h hd h1 hδ Y) (abs_nonneg _)).trans_eq ?_
    unfold blockEnvelope K L
    ring
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul K) (hj.const_mul L), integral_const_mul, integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hb hK)
    (mul_le_mul_of_nonneg_left hc hL)).trans_eq ?_
  unfold interactionScale marginScale K L fourPenalty
  ring

end TMO
