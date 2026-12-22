/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.GaussianRepresentation.PopulationOracle
public import TMO.Shared.Screening.ScreeningLaw
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Population screening law and conditional means

Use the original spatial covariance for population screening and the
centered primary residual vector for both conditional expectations.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- The selection event for the population oracle. -/
def Model.populationEvent (δ : ℝ) (i k : Fin n) : Set (Data n d) :=
  {Y | δ ≤ |oracleScreen (M.populationOracle Y) i k|}

theorem Model.populationEvent_measurable (δ : ℝ) (i k : Fin n) :
    MeasurableSet (M.populationEvent δ i k) :=
  measurableSet_le measurable_const
    ((measurable_oracleScreen i k).comp M.measurable_populationOracle).norm

/-- Display `eq: population residualized screening representation`. -/
theorem Model.population_H (δ : ℝ) (i k : Fin n) :
    M.P.real (M.populationEvent δ i k) = M.H δ 1 (M.units.mat i k) := by
  obtain ⟨G,hg,-,he⟩ := M.population_regression.1.weighted_gram M.aux_posDef
  have hx (Y : Data n d) : oracleScreen (M.populationOracle Y) i k =
      (∑ j, M.θ j * (G Y j i * G Y j k)) / d :=
    congrArg (fun t : ℝ ↦ t / d) (he Y i k)
  unfold populationEvent H
  simp_rw [hx]
  simpa only [M.units.diagonal, one_mul, sqrt_one, div_one] using hg.gram_tail M.θ i k δ

/-- Information in the primary empirical residuals. -/
noncomputable abbrev primaryInfo (n d : ℕ) : MeasurableSpace (Data n d) :=
  MeasurableSpace.comap primary inferInstance

theorem primaryInfo_le (n d : ℕ) : primaryInfo n d ≤ (inferInstance : MeasurableSpace (Data n d)) :=
  measurable_primary.comap_le

/-- The two terms in `eq: variance conditional means`. -/
noncomputable def Model.feasibleMean (δ : ℝ) : Data n d → ℝ :=
  M.P[fun Y ↦ estimate Y 0 δ | primaryInfo n d]

noncomputable def Model.populationMean (δ : ℝ) : Data n d → ℝ :=
  M.P[M.populationEstimate δ | primaryInfo n d]

theorem Model.memLp_feasibleMean (δ : ℝ) : MemLp (M.feasibleMean δ) 2 M.P :=
  (M.memLp_estimate 0 δ).condExp one_le_two

theorem Model.memLp_populationMean (δ : ℝ) : MemLp (M.populationMean δ) 2 M.P :=
  (M.memLp_populationEstimate δ).condExp one_le_two

end TMO
