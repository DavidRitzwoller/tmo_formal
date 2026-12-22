/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Model.Asymptotics
public import TMO.Shared.Projection.Projection
public import ELU.Algebra.Matrices.ResidualScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary covariance bounds

The leading row of the outcome covariance controls the rank-one correction.
The Schur complement determines the weights. The reference variance uses
the auxiliary block before regression.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter ELU Matrix Real Finset
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Absolute spectral bound for each of the two correlation factors. -/
theorem Correlation.spectral (A : Correlation b n) (j : Fin n) :
    |A.psd.1.eigenvalues j| ≤ b.C := by
  obtain ⟨hl, hu⟩ := eigenvalue_bounds A.psd.1 A.lower A.upper j
  rwa [abs_of_pos (b.lower.trans_le hl)]

/-- The leading row with the diagonal entry omitted. -/
theorem Model.outcome_row_bound :
    (∑ j : Fin d, M.outcomes.mat 0 j.succ ^ 2) ≤ b.C ^ 2 :=
  offDiag_row_sum_sq_le M.outcomes.psd.1 M.outcomes.spectral

/-- Each rotation weight is bounded above and away from zero. -/
theorem Model.θ_bounds (j : Fin d) : b.c ≤ M.θ j ∧ M.θ j ≤ b.C :=
  eigenvalue_bounds M.aux_posDef.1 M.aux_lower M.aux_upper j

/-- The squared length of the vector of weights is comparable to d. -/
theorem Model.θ_sq_bounds :
    (d : ℝ) * b.c ^ 2 ≤ (∑ j, M.θ j ^ 2) ∧ (∑ j, M.θ j ^ 2) ≤ (d : ℝ) * b.C ^ 2 :=
  sum_sq_between b.lower.le M.θ_bounds

/-- The Euclidean length used in the weighted product law is nonzero. -/
theorem Model.θ_sq_pos (hd : 0 < d) : 0 < ∑ j, M.θ j ^ 2 :=
  (mul_pos (by exact_mod_cast hd) (pow_pos b.lower _)).trans_le M.θ_sq_bounds.1

/-- Trace identity of the residual covariance, expressed as a sum of weights. -/
theorem Model.θ_trace :
    (∑ j, M.θ j) = (d : ℝ) - ∑ j : Fin d, M.outcomes.mat 0 j.succ ^ 2 :=
  (sum_eigenvalues M.aux_posDef.1).trans (residualCov_trace M.outcomes.diagonal)

/-- The comparison constant is the same for every pair and every row. -/
theorem Model.θ_normalized (j : Fin d) :
    |M.θ j / √(∑ l, M.θ l ^ 2)| ≤ (b.C / b.c) / √(d : ℝ) :=
  normalized_weight_bound b.lower M.θ_bounds j

/-- Squared Frobenius norm of the auxiliary block before correction. -/
noncomputable def Model.blockSq : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, M.outcomes.mat i.succ j.succ ^ 2

/-- The principal submatrix satisfies the original quadratic bounds. -/
theorem Model.blockSq_bounds :
    (d : ℝ) * b.c ^ 2 ≤ M.blockSq ∧ M.blockSq ≤ (d : ℝ) * b.C ^ 2 :=
  principal_sum_sq_bounds M.outcomes.psd.1 b.lower.le M.outcomes.lower M.outcomes.upper

/-- Correction to the squared Frobenius norm from the leading row. -/
theorem Model.θ_sq_comparison :
    |(∑ j, M.θ j ^ 2) - M.blockSq| ≤ 2 * b.C ^ 3 + b.C ^ 4 := by
  unfold θ
  rw [sum_eigenvalues_sq]
  exact residualCov_frobenius_bound M.outcomes.psd.1 b.upper.le M.outcomes.spectral
    (fun y ↦ (mul_nonneg b.lower.le (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (M.outcomes.lower y)) M.outcomes.upper

/-- Scale before the rank-one correction. -/
theorem Model.v₀_bounds (hd : 0 < d) :
    b.c ^ 2 / d ≤ M.v₀ ∧ M.v₀ ≤ b.C ^ 2 / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  change b.c ^ 2 / d ≤ M.blockSq / (d : ℝ) ^ 2 ∧ M.blockSq / (d : ℝ) ^ 2 ≤ b.C ^ 2 / d
  constructor
  · field_simp
    simpa only [mul_comm] using M.blockSq_bounds.1
  · field_simp
    simpa only [mul_comm] using M.blockSq_bounds.2

/-- Ratio of the residual scale to the uncorrected reference scale. -/
noncomputable def Model.auxRatio : ℝ := (√(∑ j, M.θ j ^ 2) / d) / √M.v₀

/-- The two factors of d cancel in the relative scale. -/
theorem Model.auxRatio_eq (hd : 0 < d) :
    M.auxRatio = √(∑ j, M.θ j ^ 2) / √M.blockSq := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  change _ / √(M.blockSq / (d : ℝ) ^ 2) = _
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hd'.le]
  exact div_div_div_cancel_right₀ hd'.ne' _ _

/-- Explicit relative error in the display labeled
`eq: auxiliary outcome weight and scale bounds`. -/
theorem Model.auxRatio_error (hd : 0 < d) :
    |M.auxRatio - 1| ≤ ((2 * b.C ^ 3 + b.C ^ 4) / b.c ^ 2) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc := b.lower
  have hC := b.upper
  have hp : 0 < (d : ℝ) * b.c ^ 2 := by positivity
  rw [M.auxRatio_eq hd, div_div, mul_comm (b.c ^ 2)]
  exact (abs_sqrt_ratio_sub_one (M.θ_sq_pos hd).le (hp.trans_le M.blockSq_bounds.1)).trans
    (div_le_div₀ (by positivity) M.θ_sq_comparison hp M.blockSq_bounds.1)

variable {T : Type*} {A : ModelArray b T} {l : Filter T}

/-- The covariance scale comparison is uniform over laws with common bounds. -/
theorem Growth.auxRatio_one (h : Growth A l) :
    Tendsto (fun t ↦ (A.law t).auxRatio) l (𝓝 1) := by
  have hd : Tendsto (fun t ↦ (A.d t : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp h.outcomes
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (hd.const_div_atTop ((2 * b.C ^ 3 + b.C ^ 4) / b.c ^ 2))
  filter_upwards [h.outcomes.eventually (eventually_gt_atTop 0)] with t ht
  rw [Real.norm_eq_abs]
  exact (A.law t).auxRatio_error ht

end TMO
