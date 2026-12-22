/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.Projection.WeightedProjection
public import TMO.Shared.GaussianRepresentation.OracleScreen
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Ring

/-!
# Population oracle for the variance decomposition

In the proof of Lemma 4.3 the auxiliary residuals use population means
and population slopes. The primary product still uses the empirical mean.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Finset Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Population residuals in the first display of the proof of
`lem: variance bound`. -/
noncomputable def Model.populationOracle (Y : Data n d) : Fin d → Fin n → ℝ :=
  regressCols M.outcomes.mat 0 Fin.succ (fun j i ↦ Y j i - M.mean j)

/-- Infeasible statistic using the population oracle for screening. -/
noncomputable def Model.populationEstimate (δ : ℝ) (Y : Data n d) : ℝ :=
  (∑ i, ∑ k, if δ ≤ |oracleScreen (M.populationOracle Y) i k| then
    primaryProduct i k Y else 0) / (n : ℝ) ^ 2

theorem Model.measurable_populationOracle : Measurable M.populationOracle := by
  unfold populationOracle regressCols
  fun_prop

/-- Population centering keeps the spatial covariance equal to the
original spatial correlation matrix. -/
theorem Model.population_regression :
    GaussianArray M.P M.populationOracle M.units.mat M.auxCov ∧
      IndepFun M.populationOracle primary M.P := by
  have h := gaussianArray_sub_mean (X := id) IsGaussian.hasGaussianLaw_id
    (fun j _ ↦ M.mean j) M.mean_eq M.proportional
  obtain ⟨hg,hi⟩ := h.regress 0 Fin.succ (M.outcomes.diagonal 0)
    (fun j ↦ M.outcomes.psd.1.apply 0 j.succ)
  refine ⟨hg,?_⟩
  have he : primary (n := n) (d := d) =
      center ∘ (fun Y : Data n d ↦ fun i ↦ Y 0 i - M.mean 0) := by
    funext Y
    have hn : 0 < n := by have := M.three_le; omega
    simp only [primary, Function.comp_apply, sub_eq_add_neg, center_add_const hn]
  rw [he]
  exact hi.comp measurable_id (show Measurable (center (n := n)) by
    unfold center sampleMean; fun_prop)

theorem Model.memLp_populationTerm (δ : ℝ) (i k : Fin n) :
    MemLp (fun Y ↦ if δ ≤ |oracleScreen (M.populationOracle Y) i k| then
      primaryProduct i k Y else 0) 2 M.P := by
  have hm : MeasurableSet {Y | δ ≤ |oracleScreen (M.populationOracle Y) i k|} :=
    measurableSet_le measurable_const
      ((measurable_oracleScreen i k).comp M.measurable_populationOracle).norm
  exact (M.allMoments_primaryProduct i k 2 (by simp)).indicator hm.nullMeasurableSet

theorem Model.memLp_populationEstimate (δ : ℝ) : MemLp (M.populationEstimate δ) 2 M.P := by
  unfold populationEstimate
  simp only [div_eq_mul_inv]
  apply MemLp.mul_const
  exact memLp_finsetSum univ fun i _ ↦
    memLp_finsetSum univ fun k _ ↦ M.memLp_populationTerm δ i k

/-- This projection annihilates columns that are constant across units. -/
theorem Model.project_populationOracle (x : Fin n → ℝ) (hx : ∑ i, x i = 0)
    (Y : Data n d) : mixRows (projection x) (M.populationOracle Y) =
      mixRows (projection x) (M.oracle Y) := by
  funext j i
  let c := sampleMean (Y j.succ) - M.mean j.succ -
    M.outcomes.mat 0 j.succ * (sampleMean (Y 0) - M.mean 0)
  have he (k : Fin n) : M.populationOracle Y j k = M.oracle Y j k + c := by
    unfold populationOracle oracle regressCols center c
    ring
  simp only [mixRows, projection, Matrix.of_apply, he, mul_add, sum_add_distrib,
    ← Finset.sum_mul, sum_residualWeight x hx, zero_mul, add_zero]

end TMO
