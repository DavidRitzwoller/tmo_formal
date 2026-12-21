import TMO.PopulationSupport
import TMO.VarianceReduction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open TMO ELU MeasureTheory ProbabilityTheory Finset

-- Exact cancellation at the lower edge of the zero-index ray.
-- Each of the three terms in the standard deviation decomposition vanishes.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) :
    Var[M.populationEstimate 0; M.P] = 0 ∧
    lpNorm (M.feasibleMean 0 - M.populationMean 0) 2 M.P = 0 ∧ M.meanCondVar 0 = 0 := by
  have he : M.populationEstimate 0 = (fun Y ↦ estimate Y 0 0) := by
    funext Y
    simp only [Model.populationEstimate, estimate, abs_nonneg, ite_true, primaryProduct, primary]
  have vz : Var[fun _ ↦ (0 : ℝ); M.P] = 0 := by
    rw [variance_eq_integral measurable_const.aemeasurable]
    simp
  have hz := M.total_variance 0
  have h0 := M.meanCondVar_nonneg 0
  have hv := variance_nonneg (M.feasibleMean 0) M.P
  simp only [estimate_zero, vz] at hz
  refine ⟨?_, ?_, by linarith⟩
  · rw [he]
    simp only [estimate_zero, vz]
  · rw [Model.populationMean, Model.feasibleMean, he, sub_self, lpNorm_zero]

-- Two rows with zero spatial correlation have independent population
-- screening energies, even though the primary products use the sample mean.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) (i k : Fin n)
    (hik : M.units.mat i k = 0) (δ : ℝ) :
    M.populationJoint δ i i k k = M.H δ 1 1 ^ 2 := by
  have he := M.population_cov_zero δ i i k k hik hik hik hik
  rw [Model.populationDependence, eventCov, sub_eq_zero, M.population_H, M.population_H,
    M.units.diagonal, M.units.diagonal, ← sq] at he
  exact he
