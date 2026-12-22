/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.PopulationOracle.PopulationVariance
public import TMO.Bias.RarePairs.RareReference
public import TMO.Bias.Decomposition.BiasAggregation
public import ELU.Probability.Gaussian.Arrays.GaussianBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Support bounds for the two terms of the population oracle variance
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Finset Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η δ : ℝ} (M : Model b n d s)

/-- A null pair has the independent population screening law. -/
theorem Model.population_null (δ : ℝ) (i j : Fin n) (h : M.units.mat i j = 0) :
    M.P.real (M.populationEvent δ i j) = M.H δ 1 0 := by
  rw [M.population_H, h]

/-- The intersection lies inside each event, which have equal probability
for two null pairs. -/
theorem Model.population_joint_null (h : CorrectionRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) (i j k l : Fin n)
    (hi : M.units.mat i j = 0) (hk : M.units.mat k l = 0) :
    |M.populationJoint δ i j k l| ≤ (3 * exp 1) * M.V ^ η := by
  rw [populationJoint, abs_of_nonneg measureReal_nonneg]
  have hm := le_min (measureReal_mono (μ := M.P)
    (Set.inter_subset_left (s := M.populationEvent δ i j) (t := M.populationEvent δ k l)))
    (measureReal_mono Set.inter_subset_right)
  rw [M.population_null δ i j hi, M.population_null δ k l hk, min_self] at hm
  exact hm.trans (M.rare_probability h h1 hδ)

/-- `eq: population oracle covariance support bound`. -/
theorem Model.population_cov_zero (δ : ℝ) (i j k l : Fin n)
    (hik : M.units.mat i k = 0) (hil : M.units.mat i l = 0)
    (hjk : M.units.mat j k = 0) (hjl : M.units.mat j l = 0) :
    M.populationDependence δ i j k l = 0 := by
  have hi := M.population_regression.1.indep_gram i j k l hik hil hjk hjl
  have ha : MeasurableSet {x : ℝ | δ ≤ |x / d|} :=
    measurableSet_le measurable_const (measurable_id.div_const (d : ℝ)).norm
  exact eventCov_of_indep hi ha ha

theorem Model.centered_symm (i j : Fin n) : M.centeredCov i j = M.centeredCov j i :=
  M.centered_psd.1.apply j i

/-- `eq: population oracle first variance bound`. -/
theorem Model.joint_variance_bound (h : CorrectionRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    |M.jointVariance δ| ≤ (3 * b.C + 1) ^ 2 * M.V ^ 2 *
      (4 * (((s : ℝ) + 1) / n) + 6 * exp 1 * M.V ^ η) := by
  have hn := M.n_pos
  have hv := M.target_pos
  have ht := crossPair_weighted (fun i j ↦ M.units.mat i j) (fun i j ↦ M.centeredCov i j)
    (M.populationJoint δ) M.sparse M.centered_row_abs M.centered_symm
    (by positivity : 0 ≤ 3 * exp 1 * M.V ^ η) (fun i j k l ↦ by
      rw [populationJoint, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one) (M.population_joint_null h h1 hδ)
  rw [Fintype.card_fin] at ht
  rw [jointVariance, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 4)]
  refine (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ (n : ℝ) ^ 4)).trans_eq ?_
  field_simp
  ring

/-- `eq: population oracle second variance bound`. -/
theorem Model.support_variance_bound (δ : ℝ) :
    |M.supportVariance δ| ≤ 4 * (3 * b.C + 1) ^ 2 * M.V ^ 2 * (((s : ℝ) + 1) / n) := by
  have hn := M.n_pos
  have ht := dependent_quad_sum (fun i j ↦ M.units.mat i j) (fun i j ↦ M.centeredCov i j)
    (M.populationDependence δ) M.sparse M.centered_row_abs M.centered_symm
    (fun i j k l ↦ (abs_eventCov_le_left M.P _ _).trans measureReal_le_one)
    (M.population_cov_zero δ)
  rw [Fintype.card_fin] at ht
  rw [supportVariance, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 4)]
  refine (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ (n : ℝ) ^ 4)).trans_eq ?_
  field_simp

noncomputable def Bounds.populationConstant (b : Bounds) : ℝ :=
  (3 * b.C + 1) ^ 2 * (8 + 6 * exp 1)

theorem Bounds.populationConstant_nonneg (b : Bounds) :
    0 ≤ b.populationConstant := by unfold populationConstant; positivity

/-- Part (i) of `lem: variance approximation components`. -/
theorem Model.population_variance_bound (h : CorrectionRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    Var[M.populationEstimate δ; M.P] ≤ b.populationConstant * M.V ^ 2 *
      ((((s : ℝ) + 1) / n) + M.V ^ η) := by
  rw [M.population_variance]
  refine (le_abs_self _).trans ((abs_add_le _ _).trans
    ((add_le_add (M.joint_variance_bound h h1 hδ) (M.support_variance_bound δ)).trans ?_))
  unfold Bounds.populationConstant
  have hv := M.target_pos
  have h0 : 0 ≤ (3 * b.C + 1) ^ 2 * M.V ^ 2 * (8 * M.V ^ η +
      6 * exp 1 * (((s : ℝ) + 1) / n)) := by positivity
  linarith only [h0]

end TMO
