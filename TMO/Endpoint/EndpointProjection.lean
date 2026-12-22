/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Endpoint.EndpointScores
public import ELU.Statistics.Covariance.GramProjectionRate
public import ELU.Algebra.Projections.ResidualComplement
public import ELU.Algebra.Projections.AbsoluteRowBound
import Mathlib.Tactic.Ring

/-!
# Mean squared difference between feasible and population row scores

The primary vector fixes the two directions to remove. The population
oracle is independent of that vector and retains the original unit
covariance. Apply the projection bound before averaging over the primary.
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

theorem meanRowGram_eq_oracleScreen (z : Fin d → Fin n → ℝ) :
    meanRowGram z = fun p ↦ oracleScreen z p.1 p.2 := by
  funext p
  simp only [meanRowGram, Fintype.card_fin, rowGram, oracleScreen, sampleMean]

/-- The Gram matrix after regression is the congruence in
`eq: threshold choice exact matrix residualization`. -/
theorem Model.projected_population_scores (Y : Data n d) (hy : GoodPrimary (primary Y)) :
    meanRowGram (mixRows (projection (primary Y)) (M.populationOracle Y)) =
      endpointScores Y := by
  rw [meanRowGram_eq_oracleScreen, M.project_populationOracle _ hy.1]
  funext p
  exact (M.screening_eq_projected Y hy.2.1 p.1 p.2).symm

theorem Model.endpoint_projection_directions :
    ∀ᵐ x ∂M.P.map (primary (n := n) (d := d)),
      EuclideanBound (1 - projection x) 1 ∧
      (∑ i, ∑ j, ((1 : Matrix (Fin n) (Fin n) ℝ) - projection x) i j ^ 2) ≤ 2 := by
  have hm : AEMeasurable (primary (n := n) (d := d)) M.P := measurable_primary.aemeasurable
  filter_upwards [(ae_map_iff hm measurableSet_goodPrimary).mpr M.ae_goodPrimary] with x hx
  have hn : 0 < n := by have := M.three_le; omega
  exact ⟨residualComplement_bound hx.1 hx.2.1, (residualComplement_sum_sq hn hx.1 hx.2.1).le⟩

/-- Display `eq: threshold choice feasible oracle mean square`. -/
theorem Model.endpoint_score_error (hd : 0 < d) :
    Integrable (fun Y ↦ empiricalMSE (endpointScores Y) (M.populationScores Y)) M.P ∧
    (∫ Y, empiricalMSE (endpointScores Y) (M.populationScores Y) ∂M.P) ≤
      9 * 2 * b.C ^ 2 * (b.C * M.V / d + 2 * (b.C * M.V) ^ 2) := by
  let : NeZero n := ⟨by have := M.three_le; omega⟩
  let : NeZero d := ⟨hd.ne'⟩
  have hw := mul_pos b.upper M.target_pos
  have ha : EuclideanBound M.units.mat (Fintype.card (Fin n) * (b.C * M.V)) := by
    refine euclideanBound_of_psd_row_sum M.units.psd (by positivity) (fun i ↦ ?_)
    rw [Fintype.card_fin, mul_left_comm]
    exact M.row_bound i
  have hb : (∑ i, ∑ j, M.auxCov i j ^ 2) ≤ Fintype.card (Fin d) * b.C ^ 2 := by
    rw [← sum_eigenvalues_sq M.aux_posDef.1, Fintype.card_fin]
    exact M.θ_sq_bounds.2
  have hp (i j : Fin n) : Measurable (fun x ↦ projection x i j) := by
    simp only [projection, Matrix.of_apply, residualWeight]
    fun_prop
  obtain ⟨hg, hi⟩ := M.population_regression
  obtain ⟨hint, hle⟩ := hg.empiricalMSE_projection_rate (P := projection)
    measurable_primary.aemeasurable hi.symm hp ha hw.le M.units.diagonal
    (sq_nonneg b.C) hb (by norm_num : (0 : ℝ) ≤ 2) M.endpoint_projection_directions
  have he : (fun Y ↦ empiricalMSE
      (meanRowGram (mixRows (projection (primary Y)) (M.populationOracle Y)))
      (meanRowGram (M.populationOracle Y))) =ᵐ[M.P]
      (fun Y ↦ empiricalMSE (endpointScores Y) (M.populationScores Y)) := by
    filter_upwards [M.ae_goodPrimary] with Y hy
    rw [M.projected_population_scores Y hy, meanRowGram_eq_oracleScreen]
    rfl
  rw [Fintype.card_fin] at hle
  exact ⟨hint.congr he, (integral_congr_ae he.symm).trans_le hle⟩

end TMO
