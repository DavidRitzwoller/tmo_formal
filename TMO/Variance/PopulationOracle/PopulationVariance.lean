/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.PopulationOracle.PopulationScreening
public import ELU.Algebra.FiniteSums.PairContractions
public import ELU.Probability.Conditional.SelectedGaussianProducts
public import ELU.Probability.Conditional.PairVariance
import Mathlib.Tactic.Ring

/-!
# Exact population oracle variance

The two contractions from Wick's formula multiply a joint selection
probability. The third multiplies a covariance of selection indicators.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Joint selection probability for the population oracle. -/
noncomputable def Model.populationJoint (δ : ℝ) (i j k l : Fin n) : ℝ :=
  M.P.real (M.populationEvent δ i j ∩ M.populationEvent δ k l)

/-- Covariance of the population oracle selection events. -/
noncomputable def Model.populationDependence (δ : ℝ) (i j k l : Fin n) : ℝ :=
  eventCov M.P (M.populationEvent δ i j) (M.populationEvent δ k l)

/-- Each selected product contributing to the statistic. -/
noncomputable def Model.populationTerm (δ : ℝ) (i j : Fin n) : Data n d → ℝ :=
  (M.populationEvent δ i j).indicator (primaryProduct i j)

theorem Model.populationTerm_eq (δ : ℝ) (i j : Fin n) (Y : Data n d) :
    M.populationTerm δ i j Y = if δ ≤ |oracleScreen (M.populationOracle Y) i j| then
      primaryProduct i j Y else 0 := by
  by_cases h : δ ≤ |oracleScreen (M.populationOracle Y) i j| <;>
    simp [populationTerm, populationEvent, h]

theorem Model.population_cov (δ : ℝ) (i j k l : Fin n) :
    cov[M.populationTerm δ i j, M.populationTerm δ k l; M.P] =
      crossPair (fun u v ↦ M.centeredCov u v) i j k l * M.populationJoint δ i j k l +
        M.centeredCov i j * M.centeredCov k l * M.populationDependence δ i j k l := by
  let S (u v : Fin n) := {Z : Fin d → Fin n → ℝ | δ ≤ |oracleScreen Z u v|}
  have hm (u v : Fin n) : MeasurableSet (S u v) :=
    measurableSet_le measurable_const (measurable_oracleScreen u v).norm
  exact M.primary_vector.selected_product_covariance M.population_regression.2.symm
    M.measurable_populationOracle (hm i j) (hm k l) i j k l

/-- First term of `eq: population oracle exact variance decomposition`. -/
noncomputable def Model.jointVariance (δ : ℝ) : ℝ :=
  (∑ i, ∑ j, ∑ k, ∑ l,
    crossPair (fun u v ↦ M.centeredCov u v) i j k l * M.populationJoint δ i j k l) /
      (n : ℝ) ^ 4

/-- Second term of the same decomposition. -/
noncomputable def Model.supportVariance (δ : ℝ) : ℝ :=
  (∑ i, ∑ j, ∑ k, ∑ l,
    M.centeredCov i j * M.centeredCov k l * M.populationDependence δ i j k l) /
      (n : ℝ) ^ 4

theorem Model.population_variance (δ : ℝ) :
    Var[M.populationEstimate δ; M.P] = M.jointVariance δ + M.supportVariance δ := by
  have hm (i j : Fin n) : MemLp (M.populationTerm δ i j) 2 M.P := by
    rw [show M.populationTerm δ i j = _ from funext (M.populationTerm_eq δ i j)]
    exact M.memLp_populationTerm δ i j
  have hv := variance_pair_average hm
  simp only [M.population_cov, Fintype.card_fin, sum_add_distrib, add_div] at hv
  have he : M.populationEstimate δ =
      fun Y ↦ (∑ i, ∑ j, M.populationTerm δ i j Y) / (n : ℝ) ^ 2 := by
    funext Y
    simp only [M.populationTerm_eq, populationEstimate]
  rw [he]
  exact hv

end TMO
