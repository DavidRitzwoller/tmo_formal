/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.GaussianRepresentation.PopulationOracle
public import TMO.Shared.Covariance.BlockScale
public import ELU.Statistics.EmpiricalDistributions.GaussianIQR
public import ELU.Asymptotics.NormalApproximation.NullGramCDF
import Mathlib.Tactic.Ring

/-!
# Ordered row scores and the population null approximation for Theorem 5.2

Use the simplified screening statistic with the designated outcome zero.
The population comparison removes the population mean and coefficient
but retains the original spatial correlation matrix.
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Real
namespace TMO

variable {b : Bounds} {n d s : ℕ}

/-- The ordered list in the empirical quantile, with the diagonal. -/
noncomputable def endpointScores (Y : Data n d) (p : Fin n × Fin n) :=
  screening Y 0 p.1 p.2

/-- The infeasible entries in the proof of Theorem 5.2. -/
noncomputable def Model.populationScores (M : Model b n d s) (Y : Data n d) (p : Fin n × Fin n) :=
  oracleScreen (M.populationOracle Y) p.1 p.2

theorem Model.measurable_populationScores (M : Model b n d s) (p : Fin n × Fin n) :
    Measurable (fun Y ↦ M.populationScores Y p) :=
  (measurable_oracleScreen p.1 p.2).comp M.measurable_populationOracle

/-- Display `eq: threshold choice oracle null cdf`. One constant works
for every null ordered pair and every real cutoff. -/
theorem Bounds.population_null_cdf (b : Bounds) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n d s : ℕ} (M : Model b n d s), 0 < d →
      ∀ i k, M.units.mat i k = 0 → ∀ x : ℝ,
        |M.P.real {Y | M.populationScores Y (i, k) ≤ x * √M.v₀} -
          cdf (gaussianReal 0 1) x| ≤ K / √d := by
  obtain ⟨B, hb, hB⟩ := berryEsseen.{0}
  have hc := b.lower
  have hC := b.upper
  let c := min 1 (b.c ^ 2 / b.C ^ 2)
  have hp : 0 < c := by unfold c; positivity
  have he : 0 ≤ b.blockError := by unfold blockError; positivity
  refine ⟨B * (64 * (b.C / b.c)) + (2 * c)⁻¹ * b.blockError, by positivity, ?_⟩
  intro n d s M hd i k hz x
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : ((∑ j, M.θ j ^ 2) / (d : ℝ) ^ 2) / M.v₀ = M.squaredRatio := by
    change ((∑ j, M.θ j ^ 2) / (d : ℝ) ^ 2) / (M.blockSq / (d : ℝ) ^ 2) = _
    exact div_div_div_cancel_right₀ (pow_ne_zero 2 hd'.ne') _ _
  have hl : c ≤ ((∑ j, M.θ j ^ 2) / (d : ℝ) ^ 2) / M.v₀ := by
    rw [hr]
    exact (min_le_right _ _).trans (M.squaredRatio_bounds hd).1
  have h := M.population_regression.1.null_gram_cdf_error M.aux_posDef hB hb.le
    i k (M.units.diagonal i) (M.units.diagonal k) hz (M.θ_sq_pos hd) M.θ_normalized
    (M.v₀_pos hd) hp (min_le_left _ _) hl x
  have hs : √(d : ℝ) ≤ d :=
    sqrt_le_self_iff.mpr (.inr (by exact_mod_cast hd))
  refine h.trans ?_
  have hq : |((∑ j, M.θ j ^ 2) / (d : ℝ) ^ 2) / M.v₀ - 1| ≤ b.blockError / √d := by
    rw [hr]
    exact (M.squaredRatio_error hd).trans (div_le_div_of_nonneg_left he (by positivity) hs)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (by positivity))).trans_eq ?_
  ring

end TMO
