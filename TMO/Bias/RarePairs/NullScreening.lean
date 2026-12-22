/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.Residualization.ScreeningPerturbation
public import TMO.Shared.Screening.ConditionalSelection
public import TMO.Model.BiasRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A null pair under the conditional screening law

The feasible probability averages to the probability that enters
the definition of the threshold set. The local radius controls both
rotated variances without dividing by an estimated correlation.
-/

@[expose] public section
open MeasureTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- The conditional probability as a function of the original data. -/
noncomputable def Model.feasibleH (i k : Fin n) (δ : ℝ) (Y : Data n d) : ℝ :=
  M.H δ (ψ (M.projectedCov (primary Y)) i k) (ρ (M.projectedCov (primary Y)) i k)

theorem Model.feasibleH_integrable (i k : Fin n) (δ : ℝ) :
    Integrable (M.feasibleH i k δ) M.P :=
  integrable_condExp.congr (M.conditional_screening i k δ)

/-- The probability in `eq: rare feasible probability envelope`. -/
theorem Model.feasibleH_mean (i k : Fin n) (δ : ℝ) :
    (∫ Y, M.feasibleH i k δ Y ∂M.P) = M.selectedProb i k δ := by
  have he := M.conditional_screening i k δ
  unfold feasibleH
  rw [← integral_congr_ae he, integral_condExp measurable_primary.comap_le]
  exact integral_indicator_one (measurableSet_le measurable_const (measurable_screening 0 i k).norm)

/-- The second moment used for the good event in `eq: rare screening good event`. -/
theorem Model.R_second (i k : Fin n) :
    (∫ Y, M.R i k Y ^ 2 ∂M.P) ≤ (3 * b.momentConstant * M.V) ^ 2 := by
  have he := lpNorm_even_pow (M.allMoments_R i k).integrable.aestronglyMeasurable
    (by decide : 0 < 1)
  have hh := M.R_norm i k (m := 1) one_pos
  simp only [Nat.cast_one, mul_one] at he hh
  rw [← he]
  exact pow_le_pow_left₀ lpNorm_nonneg hh _

/-- Logarithmic level for the probability comparison. -/
noncomputable def Model.level : ℝ := quadraticLevel d (log M.V⁻¹)

theorem Model.level_one (hl : 1 ≤ log M.V⁻¹) : 1 ≤ M.level :=
  hl.trans (le_add_of_nonneg_left (sqrt_nonneg _))

theorem Model.localSize_eq : M.localSize = M.V * M.level := rfl

theorem Model.null_oracle_radius (hv : M.smallCentering) (i k : Fin n)
    (hn : M.units.mat i k = 0) :
    |ψ M.centeredCov i k - 1| + |M.centeredCov i k| ≤ 2 * M.D := by
  have he : |M.centeredCov i k| ≤ M.D := by
    simpa only [D, hn, sub_zero] using M.centered_error i k
  linarith only [he, M.oracle_scale_close hv i k]

theorem Model.null_projected_radius (i k : Fin n) (hn : M.units.mat i k = 0)
    (Y : Data n d) (h : M.D + M.R i k Y ≤ 1 / 2) :
    |ψ (M.projectedCov (primary Y)) i k - 1| + |M.projectedCov (primary Y) i k| ≤
      2 * (M.D + M.R i k Y) := by
  have he := M.projected_error i k Y
  rw [hn, sub_zero] at he
  linarith only [he, M.feasible_scale_close i k Y h]

theorem Model.inverse_log_exp : exp (-log M.V⁻¹) = M.V := by
  rw [log_inv, neg_neg, exp_log M.target_pos]

theorem Model.floor_le (hl : 1 ≤ log M.V⁻¹) {η : ℝ} (hη : η ≤ 1) :
    exp (-log M.V⁻¹) ≤ M.V ^ η := by
  have hv : M.V ≤ 1 := M.inverse_log_exp ▸ (exp_le_one_iff.mpr (by linarith : -log M.V⁻¹ ≤ 0))
  rw [M.inverse_log_exp]
  exact (rpow_one M.V).symm.trans_le (rpow_le_rpow_of_exponent_ge M.target_pos hv hη)

end TMO
