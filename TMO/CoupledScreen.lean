/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module


public import TMO.TransferMean
public import TMO.ConditionalVarianceExpansion
import Mathlib.Tactic.Ring

/-!
# Coupling the feasible and population selections

For fixed primary residuals the same Gaussian population array is used
at both endpoints. Projection removes both centering constants.
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Matrix Finset
namespace TMO
variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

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

/-- Feasible event when the primary residual vector is frozen at x. -/
def Model.fitEvent (x : Fin n → ℝ) (δ : ℝ) (i j : Fin n) : Set (Data n d) :=
  {Y | δ ≤ |projectedScreen x (M.populationOracle Y) i j|}

theorem Model.fitEvent_measurable (x : Fin n → ℝ) (δ : ℝ) (i j : Fin n) :
    MeasurableSet (M.fitEvent x δ i j) :=
  measurableSet_le measurable_const ((measurable_projectedScreen i j).comp
    (measurable_const.prodMk M.measurable_populationOracle)).norm

theorem Model.fitEvent_spec (δ : ℝ) (i j : Fin n) (Y : Data n d)
    (hy : GoodPrimary (primary Y)) :
    Y ∈ M.fitEvent (primary Y) δ i j ↔ δ ≤ |screening Y 0 i j| := by
  rw [M.screening_eq_projected Y hy.2.1]
  simp only [fitEvent, Set.mem_ofPred_eq, projectedScreen,
    M.project_populationOracle (primary Y) hy.1]

/-- Individual summand of the difference before averaging. -/
noncomputable def Model.changedTerm (δ : ℝ) (i j : Fin n) : Data n d → ℝ :=
  selectedTerm δ i j - M.populationTerm δ i j

theorem Model.changedTerm_lp (δ : ℝ) (i j : Fin n) : MemLp (M.changedTerm δ i j) 2 M.P :=
  (M.selected_memLp δ i j).sub (M.populationTerm_memLp δ i j)

/-- Display `eq: fixed bank feasible oracle exact difference`. -/
theorem Model.changed_average (δ : ℝ) :
    (fun Y ↦ estimate Y 0 δ) - M.populationEstimate δ = pairAverage (M.changedTerm δ) := by
  funext Y
  simp only [Pi.sub_apply, estimate, populationEstimate, pairAverage, Fintype.card_fin,
    changedTerm, selectedTerm, primaryProduct, primary, M.populationTerm_eq, sum_sub_distrib,
    sub_div]

end TMO
