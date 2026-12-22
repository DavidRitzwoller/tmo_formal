/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Reparametrization.ProjectionStability.ProjectionStability
public import ELU.Asymptotics.ModerateDeviations.ModerateAbsolute
import ELU.Probability.Gaussian.GramMatrices.GramCenterBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Shift, scale and conditional logarithmic screening rate

The relative shift uses the first moderate deviation rate in the
manuscript. The adjusted thresholds are small compared with the square
root of the number of auxiliaries by the second rate.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Filter Real
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} {T : Type*} {A : ModelArray b T} {l : Filter T}
    {R : ScreeningRows A} {K η κ : ℝ}

/-- The threshold divided by the reference standard deviation and the
square root of the log inverse variance. -/
theorem Model.endpointScale_ratio (M : Model b n d s) (hd : 0 < d) (hl : 0 < log M.V⁻¹)
    (hη : 0 < η) (κ : ℝ) :
    κ * M.endpointScale η / (√M.v₀ * √(log M.V⁻¹)) = κ * √(2 * η) := by
  have hp := M.v₀_pos hd
  unfold endpointScale
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  rw [div_eq_iff (mul_pos (Real.sqrt_pos.mpr hp) (Real.sqrt_pos.mpr hl)).ne']
  ring

/-- Cauchy–Schwarz gives a vanishing standardized conditional mean. -/
theorem ScreeningRows.Stable.shift_limit (he : R.Stable l K) (h : EndpointRates A l) :
    Tendsto (fun t ↦ R.shift t / (√(A.law t).v₀ * √(log (A.law t).V⁻¹))) l (𝓝 0) := by
  have ht := ((((he.spread_one h.toGrowth).abs).mul_const K).mul
    h.projection.sqrt).mul h.toGrowth.auxRatio_one
  rw [Real.sqrt_zero, mul_zero, zero_mul] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [he.errors, h.outcomes.eventually (eventually_gt_atTop 0),
    h.toGrowth.log_target.eventually (eventually_gt_atTop 0)] with t ht' hd hl
  rw [Real.norm_eq_abs]
  exact gramCenter_relative_le (A.law t).θ (A.law t).target_pos.le hl
    (Real.sqrt_pos.mpr ((A.law t).v₀_pos hd)) ht'.2 (R.spread t)

/-- Conditional probability estimate at every fixed positive multiplier,
as in `eq: null moderate deviation conditional conclusion`. -/
theorem ScreeningRows.Stable.conditional_rate (he : R.Stable l K) (h : EndpointRates A l)
    (hη : 0 < η) (hκ : 0 < κ) :
    LogRate l (fun t ↦ (A.law t).P.real
        {Y | κ * (A.law t).endpointScale η ≤ |R.stat t Y|})
      (fun t ↦ log (A.law t).V⁻¹) (κ ^ 2 * η) := by
  have hd := h.outcomes.eventually (eventually_gt_atTop 0)
  have hl := h.toGrowth.log_target
  have hk : 0 < κ * √(2 * η) := by positivity
  rw [show κ ^ 2 * η = (κ * √(2 * η)) ^ 2 / 2 by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring]
  refine logRate_abs_of_moderate (Ω := fun t ↦ Data (A.n t) (A.d t))
    (μ := fun t ↦ (A.law t).P) (X := R.stat) (σ := fun t ↦ √(A.law t).v₀)
    (s := R.scale) (m := R.shift) (τ := fun t ↦ κ * (A.law t).endpointScale η)
    (d := A.d) hl h.moderate hk ?_ ?_ ?_ (he.shift_limit h) (he.scale_limit h.toGrowth)
    (fun _ hu hud ↦ R.moderate h.toGrowth he.good hu hud)
  · exact hd.mono fun t ht ↦ Real.sqrt_pos.mpr ((A.law t).v₀_pos ht)
  · filter_upwards [he.good, hd] with t ht ht'
    exact R.scale_pos t ht ht'
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hd, hl.eventually (eventually_gt_atTop 0)] with t hdt hlt
    exact ((A.law t).endpointScale_ratio hdt hlt hη κ).symm

end TMO
