/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.NullPairs.NullEndpointMoments
public import TMO.Variance.ConditionalVariance.NullPairs.NullWeightSums
import Mathlib.Tactic.Ring

/-!
# The fourth covariance class

Complete the disjoint-null calculation in
`lem: feasible product screening covariance classes`. The interaction
and marginal remainders are summed in absolute value. The signed
linear term uses the unrestricted cancellation before bounding the
excluded completions.
-/

@[expose] public section
open ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {η δ : ℝ}

theorem Model.classFour_remainder (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    |M.classFour δ - quadPart (disjointZeros (fun i j ↦ M.units.mat i j)) (M.fourEffect δ)| ≤
      M.interactionScale η * (12 * ((3 * b.C + 2) * M.V) ^ 2) +
        M.marginScale η * (4 * b.C ^ 3 * M.V) := by
  have he : M.classFour δ = quadPart (disjointZeros (fun i j ↦ M.units.mat i j))
      (M.clippedTerm δ) := by
    apply quadPart_congr
    intro i j k l
    simp [supportedPair, disjointZeros]
  rw [he, ← quadPart_sub]
  refine (abs_quadPart_le (fun i j k l ↦ add_nonneg
    (mul_nonneg (M.interactionScale_nonneg η) (M.interactionWeight_nonneg i j k l M.target_pos.le))
    (mul_nonneg (M.marginScale_nonneg η) (M.squareWeight_nonneg i j k l)))
    (fun _ _ _ _ hd ↦ M.fourEffect_error h hd h1 hδ)).trans ?_
  rw [quadAverage_add, quadAverage_scale, quadAverage_scale]
  exact add_le_add (mul_le_mul_of_nonneg_left M.interaction_average (M.interactionScale_nonneg η))
    (mul_le_mul_of_nonneg_left M.square_average (M.marginScale_nonneg η))

noncomputable def Bounds.interactionConstant (b : Bounds) : ℝ :=
  4 * b.crossFactor * (3 * exp 1 ^ 2) * b.fourMoment * (12 * (3 * b.C + 2) ^ 2)

noncomputable def Bounds.marginConstant (b : Bounds) : ℝ :=
  b.marginPenalty * (3 * exp 1 ^ 2) * (b.blockSumConstant * ((2 * b.C + 1) ^ 2 + 1)) *
    (4 * b.C ^ 3)

theorem Bounds.interactionConstant_nonneg (b : Bounds) : 0 ≤ b.interactionConstant := by
  have := b.crossFactor_nonneg
  have := b.fourMoment_nonneg
  unfold interactionConstant
  positivity

theorem Bounds.marginConstant_nonneg (b : Bounds) : 0 ≤ b.marginConstant := by
  have := b.marginPenalty_nonneg
  have := b.blockSumConstant_nonneg
  have := b.upper
  unfold marginConstant
  positivity

noncomputable def Bounds.fourConstant (b : Bounds) : ℝ :=
  b.interactionConstant + 8 * b.marginConstant + 36 * b.restrictedLinear

theorem Bounds.fourConstant_nonneg (b : Bounds) : 0 ≤ b.fourConstant := by
  have := b.interactionConstant_nonneg
  have := b.marginConstant_nonneg
  have := b.restrictedLinear_nonneg
  unfold fourConstant
  positivity

theorem Model.classFour_bound (h : VarianceRegime M) (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η) :
    |M.classFour δ| ≤ b.fourConstant * M.V ^ 2 * M.conditionalRate η := by
  have hu := (abs_sub_le (M.classFour δ)
    (quadPart (disjointZeros (fun i j ↦ M.units.mat i j)) (M.fourEffect δ)) 0)
  rw [sub_zero, sub_zero] at hu
  refine hu.trans ((add_le_add (M.classFour_remainder h h1 hδ)
    (M.restricted_fourEffect h δ)).trans ?_)
  have hi := mul_le_mul_of_nonneg_left (M.rate_ge_floor h η)
    (mul_nonneg b.interactionConstant_nonneg (sq_nonneg M.V))
  have hm := mul_le_mul_of_nonneg_left (M.conditional_level h η 2)
    (mul_nonneg b.marginConstant_nonneg (sq_nonneg M.V))
  have hr := mul_le_mul_of_nonneg_left (M.rate_ge_sparse h η)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36) b.restrictedLinear_nonneg) (sq_nonneg M.V))
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add hi hm) hr).trans_eq ?_)
  · unfold interactionScale marginScale D Bounds.interactionConstant Bounds.marginConstant
    ring
  · unfold Bounds.fourConstant
    rw [Nat.cast_ofNat]
    ring

end TMO
