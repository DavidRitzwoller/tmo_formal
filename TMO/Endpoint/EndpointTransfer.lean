/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Endpoint.EndpointDistribution
public import TMO.Endpoint.EndpointProjection
public import ELU.Statistics.EmpiricalDistributions.EmpiricalMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Transferring the population empirical limit to the feasible scores
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Filter Real
open scoped Topology
namespace TMO

variable {b : Bounds} {T : Type*} {A : ModelArray b T} {l : Filter T}

theorem EndpointRates.projection_zero (h : EndpointRates A l) :
    Tendsto (fun t ↦ (A.d t : ℝ) * (A.law t).V ^ 2) l (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_ h.projection
  filter_upwards [h.toGrowth.log_target.eventually (eventually_ge_atTop 1)] with t ht
  exact le_mul_of_one_le_right (by positivity) ht

/-- Display `eq: threshold choice normalized feasible oracle mean square`. -/
theorem EndpointRates.normalized_score_error (h : EndpointRates A l) :
    Tendsto (fun t ↦ (∫ Y, empiricalMSE (endpointScores Y)
      ((A.law t).populationScores Y) ∂(A.law t).P) / (A.law t).v₀) l (𝓝 0) := by
  have he := ((h.toGrowth.target_zero.const_mul b.C).add
    (h.projection_zero.const_mul (2 * b.C ^ 2))).const_mul (9 * 2 * b.C ^ 2 / b.c ^ 2)
  simp only [mul_zero, zero_add] at he
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [h.outcomes.eventually (eventually_gt_atTop 0)] with t ht
    exact div_nonneg (integral_nonneg fun _ ↦ empiricalMSE_nonneg _ _) ((A.law t).v₀_pos ht).le
  filter_upwards [h.outcomes.eventually (eventually_gt_atTop 0)] with t ht
  have hd : (0 : ℝ) < A.d t := by exact_mod_cast ht
  have hc := b.lower
  have hu := ((A.law t).endpoint_score_error ht).2
  have hh := (integral_nonneg fun _ ↦ empiricalMSE_nonneg _ _).trans hu
  refine (div_le_div₀ hh hu (by positivity : 0 < b.c ^ 2 / (A.d t : ℝ))
    ((A.law t).v₀_bounds ht).1).trans_eq ?_
  field_simp

/-- With probability tending to one, the empirical distribution at each
fixed standardized cutoff is close to the standard normal CDF. -/
theorem EndpointRates.feasible_cdf (h : EndpointRates A l) (x : ℝ) :
    Tendsto (fun z ↦ empiricalCDF (endpointScores z.2) (x * √(A.law z.1).v₀))
      (probabilityFilter (fun t ↦ (A.law t).P) l) (𝓝 (cdf (gaussianReal 0 1) x)) := by
  let : ∀ t, NeZero (A.n t) := fun t ↦ ⟨by have := (A.law t).three_le; omega⟩
  have hd := h.outcomes.eventually (eventually_gt_atTop 0)
  exact empiricalCDF_limit (I := fun t ↦ Fin (A.n t) × Fin (A.n t))
    (Ω := fun t ↦ Data (A.n t) (A.d t)) (μ := fun t ↦ (A.law t).P)
    (X := fun _ ↦ endpointScores) (Y := fun t ↦ (A.law t).populationScores)
    (v := fun t ↦ (A.law t).v₀) (F := fun y ↦ cdf (gaussianReal 0 1) y)
    (hd.mono fun t ht ↦ (A.law t).v₀_pos ht)
    (hd.mono fun t ht ↦ ((A.law t).endpoint_score_error ht).1)
    h.normalized_score_error (fun t ↦ (A.law t).measurable_populationScores)
    h.population_cdf_mean h.population_cdf_variance (gaussian_cdf_deriv x).continuousAt

end TMO
