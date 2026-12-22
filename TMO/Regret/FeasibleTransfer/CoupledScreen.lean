/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.TransferMean
public import TMO.Variance.ConditionalVariance.ConditionalVarianceExpansion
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
