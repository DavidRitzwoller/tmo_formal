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
