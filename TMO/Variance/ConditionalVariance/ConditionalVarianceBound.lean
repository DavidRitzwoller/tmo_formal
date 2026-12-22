/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.Clipping.ClippingBound
public import TMO.Variance.ConditionalVariance.CenteredContribution
public import TMO.Variance.ConditionalVariance.RepeatedIndices.RepeatedContribution
public import TMO.Variance.ConditionalVariance.NullPairs.NullCrossRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expected conditional variance

Part (iii) of `lem: variance approximation components`. Add the four
changes to the centered Gaussian contribution, using the same normalizer
for every threshold.
-/

@[expose] public section
open Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {η δ : ℝ}

theorem Model.support_fraction (h : VarianceRegime M) :
    ((s : ℝ) + 1) / n ≤ 2 * (s * √d / n) := by
  have hs : 1 ≤ (s : ℝ) := by exact_mod_cast M.sparsity_pos
  have hd : 1 ≤ √d := Real.one_le_sqrt.mpr (by exact_mod_cast h.outcomes)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [hs, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg s)]

theorem Model.fixed_centered_rate (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    M.fixedContribution M.centeredCov δ ≤
      4 * b.centeredConstant * M.V ^ 2 * M.conditionalRate η := by
  have ht : ((s : ℝ) + 1) / n + M.V ^ η + s * √d / n ≤ 4 * M.conditionalRate η := by
    linarith only [M.support_fraction h, M.rate_ge_floor h η, M.rate_ge_sparse h η]
  exact (M.fixed_centered_bound h h1 hδ).trans
    ((mul_le_mul_of_nonneg_left ht (mul_nonneg b.centeredConstant_nonneg (sq_nonneg _))).trans_eq
      (by ring))

theorem Model.classOne_rate (h : VarianceRegime M) (h1 : η ≤ 1) (δ : ℝ) :
    |M.classOne δ| ≤ b.clippingConstant * M.V ^ 2 * M.conditionalRate η := by
  have ht := (M.floor_le h.log h1).trans (M.rate_ge_floor h η)
  rw [M.inverse_log_exp] at ht
  rw [mul_assoc b.clippingConstant]
  refine (M.classOne_bound h δ).trans ?_
  rw [pow_succ M.V 2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
    b.clippingConstant_pos.le

noncomputable def Bounds.projectionConstant (b : Bounds) : ℝ :=
  b.clippingConstant + b.repeatedConstant + 36 * b.supportCross + b.fourConstant

theorem Bounds.projectionConstant_nonneg (b : Bounds) : 0 ≤ b.projectionConstant := by
  have := b.clippingConstant_pos
  have := b.repeatedConstant_nonneg
  have := b.supportCross_nonneg
  have := b.fourConstant_nonneg
  unfold projectionConstant
  positivity

theorem Model.projected_bound (h : VarianceRegime M) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    |M.projectedContribution δ| ≤ b.projectionConstant * M.V ^ 2 * M.conditionalRate η := by
  rw [M.covariance_classes h]
  have h12 := (abs_add_le _ _).trans (add_le_add (M.classOne_rate h h1 δ)
    (M.classTwo_bound h h0 h1 hδ))
  have h123 := (abs_add_le _ _).trans (add_le_add h12 (M.classThree_rate h δ η))
  refine (abs_add_le _ _).trans ((add_le_add h123 (M.classFour_bound h h1 hδ)).trans_eq ?_)
  unfold Bounds.projectionConstant
  ring

noncomputable def Bounds.conditionalVarianceConstant (b : Bounds) : ℝ :=
  4 * b.centeredConstant + b.projectionConstant

theorem Bounds.conditionalVarianceConstant_nonneg (b : Bounds) :
    0 ≤ b.conditionalVarianceConstant :=
  add_nonneg (mul_nonneg (by norm_num) b.centeredConstant_nonneg) b.projectionConstant_nonneg

theorem Model.meanCondVar_bound (h : VarianceRegime M) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    M.meanCondVar δ ≤ b.conditionalVarianceConstant * M.V ^ 2 * M.conditionalRate η := by
  rw [M.meanCondVar_expansion]
  refine (add_le_add (M.fixed_centered_rate h h1 hδ)
    ((le_abs_self _).trans (M.projected_bound h h0 h1 hδ))).trans_eq ?_
  unfold Bounds.conditionalVarianceConstant
  ring

end TMO
