/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.SelectionCovariance
public import TMO.Variance.VarianceReduction
public import ELU.Probability.Conditional.ConditionalPairVariance
public import ELU.Probability.Conditional.ConditionalEventCovariance

/-!
# Conditional products of two selection events
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Four primary residual factors, retaining repeated indices. -/
noncomputable def primaryFourth (i j k l : Fin n) (Y : Data n d) : ℝ :=
  primaryProduct i j Y * primaryProduct k l Y

theorem Model.primaryFourth_moments (i j k l : Fin n) : AllMoments M.P (primaryFourth i j k l) :=
  (M.allMoments_primaryProduct i j).mul (M.allMoments_primaryProduct k l)

/-- The conditional covariance version in the first line of
`eq: conditional covariance exact comparison`. -/
theorem Model.conditional_selected_covariance (δ : ℝ) (i j k l : Fin n) :
    M.P[selectedTerm δ i j * selectedTerm δ k l | primaryInfo n d] -
      M.P[selectedTerm δ i j | primaryInfo n d] * M.P[selectedTerm δ k l | primaryInfo n d]
      =ᵐ[M.P] fun Y ↦ primaryFourth i j k l Y *
        M.Ψ (M.projectedCov (primary Y)) δ i j k l := by
  let p (i j : Fin n) (x : Fin n → ℝ) (z : Fin d → Fin n → ℝ) :=
    δ ≤ |projectedScreen x z i j|
  have hp (a b : Fin n) :
      MeasurableSet {z : (Fin n → ℝ) × (Fin d → Fin n → ℝ) | p a b z.1 z.2} :=
    measurableSet_le measurable_const (measurable_projectedScreen a b).norm
  have he (a b : Fin n) : selectedTerm δ a b =ᵐ[M.P] fun Y ↦ primaryProduct a b Y *
      {Z | p a b (primary Z) (M.oracle Z)}.indicator 1 Y := by
    filter_upwards [M.ae_goodPrimary] with Y hY
    by_cases h : δ ≤ |projectedScreen (primary Y) (M.oracle Y) a b| <;>
      simp [selectedTerm, p, M.screening_eq_projected Y hY.2.1 a b, h]
  simp_rw [M.projected_Ψ]
  exact conditional_event_covariance (p := p i j) (q := p k l)
    (f := fun x ↦ x i * x j) (g := fun x ↦ x k * x l)
    M.oracle_regression.2.symm measurable_primary M.measurable_oracle (by fun_prop) (by fun_prop)
    (M.allMoments_primaryProduct i j 2 (by simp)) (M.allMoments_primaryProduct k l 2 (by simp))
    (hp i j) (hp k l) (he i j) (he k l)

/-- The same identity with the population screening rule. -/
theorem Model.conditional_population_covariance (δ : ℝ) (i j k l : Fin n) :
    M.P[M.populationTerm δ i j * M.populationTerm δ k l | primaryInfo n d] -
      M.P[M.populationTerm δ i j | primaryInfo n d] * M.P[M.populationTerm δ k l | primaryInfo n d]
      =ᵐ[M.P] fun Y ↦ primaryFourth i j k l Y * M.Ψ M.units.mat δ i j k l := by
  let p (i j : Fin n) (_ : Fin n → ℝ) (z : Fin d → Fin n → ℝ) := δ ≤ |oracleScreen z i j|
  have hp (a b : Fin n) :
      MeasurableSet {z : (Fin n → ℝ) × (Fin d → Fin n → ℝ) | p a b z.1 z.2} :=
    measurableSet_le measurable_const ((measurable_oracleScreen a b).comp measurable_snd).norm
  have he (a b : Fin n) : M.populationTerm δ a b =ᵐ[M.P] fun Y ↦ primaryProduct a b Y *
      {Z | p a b (primary Z) (M.populationOracle Z)}.indicator 1 Y := by
    filter_upwards with Y
    by_cases h : δ ≤ |oracleScreen (M.populationOracle Y) a b| <;>
      simp [M.populationTerm_eq, p, h]
  rw [M.population_Ψ]
  exact conditional_event_covariance (p := p i j) (q := p k l)
    (f := fun x ↦ x i * x j) (g := fun x ↦ x k * x l)
    M.population_regression.2.symm measurable_primary M.measurable_populationOracle
    (by fun_prop) (by fun_prop) (M.allMoments_primaryProduct i j 2 (by simp))
    (M.allMoments_primaryProduct k l 2 (by simp)) (hp i j) (hp k l) (he i j) (he k l)

end TMO
