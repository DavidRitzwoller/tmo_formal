/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalMean.ConditionalProducts
public import ELU.Probability.Conditional.PairAverageSupport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The three terms in the conditional mean difference
-/

@[expose] public section
open MeasureTheory ELU Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Scale change relative to the population law. -/
noncomputable def Model.rawScale (i j : Fin n) (Y : Data n d) : ℝ :=
  ψ (M.projectedCov (primary Y)) i j - 1

/-- Linear part of the raw scale change. -/
noncomputable def Model.rawLinear (i j : Fin n) (Y : Data n d) : ℝ :=
  ((M.projectedCov (primary Y) i i - 1) + (M.projectedCov (primary Y) j j - 1)) / 2

/-- Remainder after removing the scale derivative on a null pair. -/
noncomputable def Model.rawRemainder (i j : Fin n) (δ : ℝ) (Y : Data n d) : ℝ :=
  M.populationChange i j δ Y - M.β δ * M.rawScale i j Y

theorem Model.allMoments_rawScale (i j : Fin n) : AllMoments M.P (M.rawScale i j) :=
  ((M.allMoments_projected i i).mul (M.allMoments_projected j j)).sqrt.sub
    (allMoments_const _)

theorem Model.allMoments_rawLinear (i j : Fin n) : AllMoments M.P (M.rawLinear i j) :=
  (((M.allMoments_projected i i).sub (allMoments_const 1)).add
    ((M.allMoments_projected j j).sub (allMoments_const 1))).div_const _

theorem Model.allMoments_rawRemainder (i j : Fin n) (δ : ℝ) :
    AllMoments M.P (M.rawRemainder i j δ) :=
  (M.allMoments_populationChange i j δ).sub ((M.allMoments_rawScale i j).const_mul _)

/-- Weighted scale on the complement of the support. -/
noncomputable def Model.meanScale (i j : Fin n) : Data n d → ℝ :=
  if M.units.mat i j = 0 then fun Y ↦ primaryProduct i j Y * M.rawScale i j Y else 0

/-- Full probability difference on the support. -/
noncomputable def Model.meanSupport (δ : ℝ) (i j : Fin n) : Data n d → ℝ :=
  if M.units.mat i j = 0 then 0 else fun Y ↦ primaryProduct i j Y * M.populationChange i j δ Y

/-- Weighted remainder on the complement of the support. -/
noncomputable def Model.meanRemainder (δ : ℝ) (i j : Fin n) : Data n d → ℝ :=
  if M.units.mat i j = 0 then fun Y ↦ primaryProduct i j Y * M.rawRemainder i j δ Y else 0

theorem Model.memLp_meanScale (i j : Fin n) : MemLp (M.meanScale i j) 2 M.P := by
  unfold meanScale
  split
  · exact ((M.allMoments_primaryProduct i j).mul (M.allMoments_rawScale i j)) 2 (by simp)
  · exact MemLp.zero

theorem Model.memLp_meanSupport (δ : ℝ) (i j : Fin n) :
    MemLp (M.meanSupport δ i j) 2 M.P := by
  unfold meanSupport
  split
  · exact MemLp.zero
  · exact ((M.allMoments_primaryProduct i j).mul (M.allMoments_populationChange i j δ)) 2
      (by simp)

theorem Model.memLp_meanRemainder (δ : ℝ) (i j : Fin n) :
    MemLp (M.meanRemainder δ i j) 2 M.P := by
  unfold meanRemainder
  split
  · exact ((M.allMoments_primaryProduct i j).mul (M.allMoments_rawRemainder i j δ)) 2 (by simp)
  · exact MemLp.zero

/-- `eq: conditional mean exact three term decomposition`. -/
theorem Model.mean_decomposition (δ : ℝ) :
    M.feasibleMean δ - M.populationMean δ =ᵐ[M.P]
      M.β δ • pairAverage M.meanScale + pairAverage (M.meanSupport δ) +
        pairAverage (M.meanRemainder δ) := by
  refine (M.conditional_difference δ).trans (.of_forall fun Y ↦ ?_)
  have he (i j : Fin n) :
      primaryProduct i j Y * M.populationChange i j δ Y =
        M.β δ * M.meanScale i j Y + M.meanSupport δ i j Y + M.meanRemainder δ i j Y := by
    by_cases h : M.units.mat i j = 0
    · simp only [meanScale, meanSupport, meanRemainder, h, ite_true, Pi.zero_apply, rawRemainder]
      ring
    · simp [meanScale, meanSupport, meanRemainder, h]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pairAverage, he, sum_add_distrib,
    ← mul_sum, add_div, mul_div_assoc]

theorem Model.mean_triangle (δ : ℝ) :
    lpNorm (M.feasibleMean δ - M.populationMean δ) 2 M.P ≤
      |M.β δ| * lpNorm (pairAverage M.meanScale) 2 M.P +
        lpNorm (pairAverage (M.meanSupport δ)) 2 M.P +
        lpNorm (pairAverage (M.meanRemainder δ)) 2 M.P := by
  have he := M.mean_decomposition δ
  rw [← toReal_eLpNorm, eLpNorm_congr_ae he, toReal_eLpNorm]
  have ha := (memLp_pairAverage M.memLp_meanScale).const_smul (M.β δ)
  have hb := memLp_pairAverage (M.memLp_meanSupport δ)
  refine (lpNorm_add_le (ha.add hb) one_le_two).trans (add_le_add_left ?_ _)
  refine (lpNorm_add_le ha one_le_two).trans_eq ?_
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs]

end TMO
