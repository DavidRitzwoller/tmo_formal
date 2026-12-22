/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Model.Model
public import ELU.Statistics.Regression.SampleMean
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# The estimand and finite moments

Unit outcome variances make the variance of every outcome mean equal to the
same target. The screened estimator has finite second moment without a
moment bound on any regression slope.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset ELU
open scoped ENNReal
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Section 4's variance identity, including for each swapped outcome. -/
theorem Model.variance_mean (j : Fin (d + 1)) :
    Var[fun Y ↦ sampleMean (Y j); M.P] = M.V := by
  have h : ∀ i, MemLp (fun Y ↦ Y j i) 2 M.P := fun i ↦ (M.gaussian_entry j i).memLp_two
  simpa only [M.proportional, M.outcomes.diagonal, mul_one, Model.V] using
    variance_sampleMean (X := fun i (Y : Data n d) ↦ Y j i) h

/-- The screening statistic is measurable even at a zero regression denominator. -/
theorem measurable_screening (j : Fin (d + 1)) (i i' : Fin n) :
    Measurable (fun Y : Data n d ↦ screening Y j i i') := by
  unfold screening residualize center sampleMean
  fun_prop

/-- Measurability of the selected pairs at a deterministic threshold. -/
theorem measurable_selected (j : Fin (d + 1)) (i i' : Fin n) (δ : ℝ) :
    MeasurableSet {Y : Data n d | δ ≤ |screening Y j i i'|} :=
  measurableSet_le measurable_const (measurable_screening j i i').norm

/-- Each summand has a finite second moment by Gaussian fourth moments.
There is no independence restriction on the selection event. -/
theorem Model.memLp_selected (j : Fin (d + 1)) (i i' : Fin n) (δ : ℝ) :
    MemLp (fun Y ↦ if δ ≤ |screening Y j i i'| then
      center (Y j) i * center (Y j) i' else 0) 2 M.P := by
  have h : ∀ i, MemLp (fun Y ↦ Y j i) 4 M.P :=
    fun i ↦ (M.gaussian_entry j i).memLp (by simp)
  have hc (k : Fin n) : MemLp (fun Y ↦ center (Y j) k) 4 M.P :=
    memLp_center (X := fun i (Y : Data n d) ↦ Y j i) h k
  have : ENNReal.HolderTriple 4 4 2 := by
    apply ENNReal.HolderTriple.of_toReal
    norm_num [Real.holderTriple_iff]
  have hp : MemLp (fun Y ↦ center (Y j) i * center (Y j) i') 2 M.P :=
    (hc i).fun_mul (hc i')
  exact hp.indicator (measurable_selected j i i' δ).nullMeasurableSet

/-- Square integrability of the actual estimator at every threshold. -/
theorem Model.memLp_estimate (j : Fin (d + 1)) (δ : ℝ) :
    MemLp (fun Y ↦ estimate Y j δ) 2 M.P := by
  unfold estimate
  simp only [div_eq_mul_inv]
  apply MemLp.mul_const
  exact memLp_finsetSum univ fun i _ ↦
    memLp_finsetSum univ fun i' _ ↦ M.memLp_selected j i i' δ

/-- Measurability of the simplified estimator for any primary column. -/
theorem measurable_estimate (j : Fin (d + 1)) (δ : ℝ) :
    Measurable (fun Y : Data n d ↦ estimate Y j δ) := by
  apply Measurable.div_const
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_
  apply Measurable.ite (measurable_selected j i k δ) _ measurable_const
  unfold center sampleMean
  fun_prop

end TMO
