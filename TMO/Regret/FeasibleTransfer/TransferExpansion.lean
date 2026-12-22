/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.CoupledScreen
public import ELU.Probability.Conditional.ConditionalCrossing
import Mathlib.Tactic.Ring

/-!
# Expected conditional variance for the transfer error
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Filter Finset
open scoped symmDiff
namespace TMO
variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Conditional covariance of two changes in screening indicators.
Both changes use a common population residual array. -/
noncomputable def Model.changeCov (δ : ℝ) (i j k l : Fin n) (x : Fin n → ℝ) : ℝ :=
  eventDifferenceCov M.P (M.fitEvent x δ i j) (M.populationEvent δ i j)
    (M.fitEvent x δ k l) (M.populationEvent δ k l)

theorem Model.changeCov_crossing (δ : ℝ) (i j k l : Fin n) (x : Fin n → ℝ) :
    |M.changeCov δ i j k l x| ≤
      4 * M.P.real (M.fitEvent x δ i j ∆ M.populationEvent δ i j) :=
  eventDifferenceCov_le M.P (M.fitEvent_measurable x δ i j)
    (M.populationEvent_measurable δ i j) (M.fitEvent_measurable x δ k l)
    (M.populationEvent_measurable δ k l)

noncomputable def Model.changeProduct (δ : ℝ) (i j k l : Fin n) (Y : Data n d) : ℝ :=
  primaryFourth i j k l Y * M.changeCov δ i j k l (primary Y)

theorem Model.changed_conditional (δ : ℝ) (i j k l : Fin n) :
    M.P[M.changedTerm δ i j * M.changedTerm δ k l | primaryInfo n d] -
      M.P[M.changedTerm δ i j | primaryInfo n d] * M.P[M.changedTerm δ k l | primaryInfo n d]
      =ᵐ[M.P] M.changeProduct δ i j k l := by
  let p (a b : Fin n) (x : Fin n → ℝ) (z : Fin d → Fin n → ℝ) :=
    δ ≤ |projectedScreen x z a b|
  let q (a b : Fin n) (_ : Fin n → ℝ) (z : Fin d → Fin n → ℝ) := δ ≤ |oracleScreen z a b|
  have hp (a b : Fin n) :
      MeasurableSet {z : (Fin n → ℝ) × (Fin d → Fin n → ℝ) | p a b z.1 z.2} :=
    measurableSet_le measurable_const (measurable_projectedScreen a b).norm
  have hq (a b : Fin n) :
      MeasurableSet {z : (Fin n → ℝ) × (Fin d → Fin n → ℝ) | q a b z.1 z.2} :=
    measurableSet_le measurable_const ((measurable_oracleScreen a b).comp measurable_snd).norm
  have h1 (a b : Fin n) : selectedTerm δ a b =ᵐ[M.P] fun Y ↦ primaryProduct a b Y *
      {Z | p a b (primary Z) (M.populationOracle Z)}.indicator 1 Y := by
    filter_upwards [M.ae_goodPrimary] with Y hy
    have he : p a b (primary Y) (M.populationOracle Y) ↔ δ ≤ |screening Y 0 a b| :=
      M.fitEvent_spec δ a b Y hy
    by_cases h : δ ≤ |screening Y 0 a b| <;> simp [selectedTerm, he, h]
  have h2 (a b : Fin n) : M.populationTerm δ a b =ᵐ[M.P] fun Y ↦ primaryProduct a b Y *
      {Z | q a b (primary Z) (M.populationOracle Z)}.indicator 1 Y := by
    filter_upwards with Y
    by_cases h : δ ≤ |oracleScreen (M.populationOracle Y) a b| <;>
      simp [M.populationTerm_eq, q, h]
  exact conditional_selection_difference (p := p i j) (q := q i j) (r := p k l) (s := q k l)
    (f := fun x ↦ x i * x j) (g := fun x ↦ x k * x l)
    M.population_regression.2.symm measurable_primary M.measurable_populationOracle
    (by fun_prop) (by fun_prop) (M.allMoments_primaryProduct i j 2 (by simp))
    (M.allMoments_primaryProduct k l 2 (by simp)) (hp i j) (hq i j) (hp k l) (hq k l)
    (h1 i j) (h2 i j) (h1 k l) (h2 k l)

theorem Model.changeProduct_integrable (δ : ℝ) (i j k l : Fin n) :
    Integrable (M.changeProduct δ i j k l) M.P :=
  (conditional_covariance_integral (primaryInfo_le n d) (M.changedTerm_lp δ i j)
    (M.changedTerm_lp δ k l) (M.changed_conditional δ i j k l)).1

noncomputable def Model.transferVariance (δ : ℝ) : ℝ :=
  M.P[Var[(fun Y ↦ estimate Y 0 δ) - M.populationEstimate δ; M.P | primaryInfo n d]]

/-- Display `eq: fixed bank feasible oracle exact conditional variance`. -/
theorem Model.transfer_expansion (δ : ℝ) :
    M.transferVariance δ =
      (∑ i, ∑ j, ∑ k, ∑ l, M.P[M.changeProduct δ i j k l]) / (n : ℝ) ^ 4 := by
  rw [transferVariance, M.changed_average, mean_condVar_pairAverage (primaryInfo_le n d)
    (M.changedTerm_lp δ), Fintype.card_fin]
  congr 1
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦
    sum_congr rfl fun l _ ↦ (conditional_covariance_integral (primaryInfo_le n d)
      (M.changedTerm_lp δ i j) (M.changedTerm_lp δ k l) (M.changed_conditional δ i j k l)).2

theorem Model.transfer_second (δ : ℝ) :
    (∫ Y, (estimate Y 0 δ - M.populationEstimate δ Y) ^ 2 ∂M.P) =
      lpNorm (M.feasibleMean δ - M.populationMean δ) 2 M.P ^ 2 + M.transferVariance δ :=
  integral_sq_sub_conditional (primaryInfo_le n d) (M.memLp_estimate 0 δ)
    (M.memLp_populationEstimate δ)

end TMO
