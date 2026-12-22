/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.ConditionalSelectionCovariance
import Mathlib.Tactic.Linarith

/-!
# Exact expansion of the expected conditional variance

Separate the weighted covariance at the centered reference matrix from
the signed change caused by the random projection.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Matrix Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Reference contribution for a fixed spatial covariance. -/
noncomputable def Model.fixedContribution (K : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) : ℝ :=
  (∑ i, ∑ j, ∑ k, ∑ l, M.P[primaryFourth i j k l] * M.Ψ K δ i j k l) / (n : ℝ) ^ 4

/-- Signed perturbation of the joint selection covariance. -/
noncomputable def Model.selectionChange (δ : ℝ) (i j k l : Fin n) (Y : Data n d) : ℝ :=
  M.Ψ (M.projectedCov (primary Y)) δ i j k l - M.Ψ M.centeredCov δ i j k l

/-- Second sum in `eq: conditional covariance exact comparison`. -/
noncomputable def Model.projectedContribution (δ : ℝ) : ℝ :=
  (∑ i, ∑ j, ∑ k, ∑ l, ∫ Y, primaryFourth i j k l Y * M.selectionChange δ i j k l Y ∂M.P) /
    (n : ℝ) ^ 4

theorem Model.selected_memLp (δ : ℝ) (i j : Fin n) : MemLp (selectedTerm δ i j) 2 M.P :=
  M.memLp_selected 0 i j δ

theorem Model.populationTerm_memLp (δ : ℝ) (i j : Fin n) :
    MemLp (M.populationTerm δ i j) 2 M.P := by
  rw [show M.populationTerm δ i j = _ from funext (M.populationTerm_eq δ i j)]
  exact M.memLp_populationTerm δ i j

theorem Model.integrable_weighted_change (δ : ℝ) (i j k l : Fin n) :
    Integrable (fun Y ↦ primaryFourth i j k l Y * M.selectionChange δ i j k l Y) M.P := by
  have ht := (conditional_covariance_integral (primaryInfo_le n d)
    (M.selected_memLp δ i j) (M.selected_memLp δ k l)
    (M.conditional_selected_covariance δ i j k l)).1
  simp only [selectionChange, mul_sub]
  exact ht.sub ((M.primaryFourth_moments i j k l).integrable.mul_const _)

/-- The conditional variance for the feasible estimator. -/
theorem Model.meanCondVar_expansion (δ : ℝ) :
    M.meanCondVar δ = M.fixedContribution M.centeredCov δ + M.projectedContribution δ := by
  have he : (fun Y ↦ estimate Y 0 δ) = pairAverage (selectedTerm (n := n) (d := d) δ) := by
    funext Y
    simp only [estimate, pairAverage, Fintype.card_fin, selectedTerm, primaryProduct, primary]
  rw [meanCondVar, he, mean_condVar_pairAverage (primaryInfo_le n d) (M.selected_memLp δ),
    Fintype.card_fin, fixedContribution, projectedContribution, ← add_div]
  simp only [← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦
    sum_congr rfl fun l _ ↦ ?_
  obtain ⟨hi,heq⟩ := conditional_covariance_integral (primaryInfo_le n d)
    (M.selected_memLp δ i j) (M.selected_memLp δ k l)
    (M.conditional_selected_covariance δ i j k l)
  simp only [heq, selectionChange, mul_sub]
  rw [integral_sub hi ((M.primaryFourth_moments i j k l).integrable.mul_const _),
    integral_mul_const, add_sub_cancel]

/-- At the population covariance, the reference expression is exactly
the mean conditional variance of the population estimator. -/
theorem Model.fixed_population_eq (δ : ℝ) :
    M.fixedContribution M.units.mat δ =
      M.P[Var[M.populationEstimate δ; M.P | primaryInfo n d]] := by
  have he : M.populationEstimate δ = pairAverage (M.populationTerm δ) := by
    funext Y
    simp only [populationEstimate, pairAverage, Fintype.card_fin, M.populationTerm_eq]
  rw [he, mean_condVar_pairAverage (primaryInfo_le n d) (M.populationTerm_memLp δ),
    Fintype.card_fin, fixedContribution]
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦
    sum_congr rfl fun l _ ↦ ?_
  rw [(conditional_covariance_integral (primaryInfo_le n d) (M.populationTerm_memLp δ i j)
    (M.populationTerm_memLp δ k l) (M.conditional_population_covariance δ i j k l)).2,
    integral_mul_const]

theorem Model.fixed_population_le (δ : ℝ) :
    M.fixedContribution M.units.mat δ ≤ Var[M.populationEstimate δ; M.P] := by
  rw [M.fixed_population_eq, ← integral_condVar_add_variance_condExp (primaryInfo_le n d)
    (M.memLp_populationEstimate δ)]
  exact le_add_of_nonneg_right (variance_nonneg _ _)

end TMO
