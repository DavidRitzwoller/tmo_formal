/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.PopulationOracle.PopulationVariance
public import TMO.Bias.RarePairs.NullScreening
public import ELU.Probability.Conditional.PairAverage

/-!
# Conditional means in the variance argument

Use independent Gaussian regression in both cases. The feasible rule
conditions on the projection, while the population rule uses uncentered
spatial correlations.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- The feasible contribution for one ordered pair. -/
noncomputable def selectedTerm (δ : ℝ) (i k : Fin n) (Y : Data n d) : ℝ :=
  if δ ≤ |screening Y 0 i k| then primaryProduct i k Y else 0

/-- Difference in selection probabilities relative to the population oracle. -/
noncomputable def Model.populationChange (i k : Fin n) (δ : ℝ) (Y : Data n d) : ℝ :=
  M.feasibleH i k δ Y - M.H δ 1 (M.units.mat i k)

theorem Model.abs_populationChange (i k : Fin n) (δ : ℝ) (Y : Data n d) :
    |M.populationChange i k δ Y| ≤ 1 := by
  apply abs_sub_le_iff.mpr
  exact ⟨sub_le_self _ (M.H_range _ _ _).1 |>.trans (M.H_range _ _ _).2,
    sub_le_self _ (M.H_range _ _ _).1 |>.trans (M.H_range _ _ _).2⟩

theorem Model.allMoments_populationChange (i k : Fin n) (δ : ℝ) :
    AllMoments M.P (M.populationChange i k δ) :=
  (allMoments_const 1).of_abs_le
    ((M.feasibleH_integrable i k δ).aestronglyMeasurable.sub aestronglyMeasurable_const)
    (.of_forall (M.abs_populationChange i k δ))

theorem Model.conditional_product (δ : ℝ) (i k : Fin n) :
    M.P[selectedTerm δ i k | primaryInfo n d] =ᵐ[M.P]
      fun Y ↦ primaryProduct i k Y * M.feasibleH i k δ Y := by
  let p (x : Fin n → ℝ) (z : Fin d → Fin n → ℝ) := δ ≤ |projectedScreen x z i k|
  have ht := condExp_weighted_indicator (p := p) M.oracle_regression.2.symm
    measurable_primary M.measurable_oracle (f := fun x ↦ x i * x k) (by fun_prop)
    (M.allMoments_primaryProduct i k).integrable
    (measurableSet_le measurable_const (measurable_projectedScreen i k).norm)
  refine (condExp_congr_ae ?_).trans (ht.trans ?_)
  · filter_upwards [M.ae_goodPrimary] with Y hY
    by_cases h : δ ≤ |projectedScreen (primary Y) (M.oracle Y) i k| <;>
      simp [selectedTerm, primaryProduct, p, M.screening_eq_projected Y hY.2.1 i k, h]
  · exact .of_forall fun Y ↦ congrArg (primaryProduct i k Y * ·) (M.projected_H (primary Y) i k δ)

theorem Model.population_conditional_product (δ : ℝ) (i k : Fin n) :
    M.P[M.populationTerm δ i k | primaryInfo n d] =ᵐ[M.P]
      fun Y ↦ primaryProduct i k Y * M.H δ 1 (M.units.mat i k) := by
  let p (_ : Fin n → ℝ) (z : Fin d → Fin n → ℝ) := δ ≤ |oracleScreen z i k|
  have ht := condExp_weighted_indicator (p := p) M.population_regression.2.symm
    measurable_primary M.measurable_populationOracle (f := fun x ↦ x i * x k) (by fun_prop)
    (M.allMoments_primaryProduct i k).integrable
    (measurableSet_le measurable_const ((measurable_oracleScreen i k).comp measurable_snd).norm)
  refine (condExp_congr_ae ?_).trans (ht.trans ?_)
  · filter_upwards with Y
    by_cases h : δ ≤ |oracleScreen (M.populationOracle Y) i k| <;>
      simp [M.populationTerm_eq, primaryProduct, p, h]
  · exact .of_forall fun Y ↦ congrArg (primaryProduct i k Y * ·) (M.population_H δ i k)

theorem Model.conditional_difference (δ : ℝ) :
    M.feasibleMean δ - M.populationMean δ =ᵐ[M.P]
      pairAverage (fun i k Y ↦ primaryProduct i k Y * M.populationChange i k δ Y) := by
  have he : (fun Y ↦ estimate Y 0 δ) = pairAverage (selectedTerm (n := n) (d := d) δ) := by
    funext Y
    simp only [estimate, pairAverage, Fintype.card_fin, selectedTerm, primaryProduct, primary]
  have hp : M.populationEstimate δ = pairAverage (M.populationTerm δ) := by
    funext Y
    simp only [populationEstimate, pairAverage, Fintype.card_fin, M.populationTerm_eq]
  have hi (i k : Fin n) : Integrable (M.populationTerm δ i k) M.P := by
    rw [show M.populationTerm δ i k = _ from funext (M.populationTerm_eq δ i k)]
    exact (M.memLp_populationTerm δ i k).integrable one_le_two
  rw [feasibleMean, populationMean, he, hp]
  have ht := (condExp_pairAverage
    (fun i k ↦ (M.memLp_selected 0 i k δ).integrable one_le_two) (M.conditional_product δ)).sub
    (condExp_pairAverage hi (M.population_conditional_product δ))
  simp only [populationChange, mul_sub, pairAverage_sub]
  exact ht

end TMO
