/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Endpoint.EndpointScores
public import ELU.Statistics.EmpiricalDistributions.GaussianEmpiricalCDF
import Mathlib.Tactic.Ring

/-!
# Population empirical distribution in the proof of Theorem 5.2
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Real Filter
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} {T : Type*} {A : ModelArray b T} {l : Filter T}

/-- Display `eq: threshold choice oracle cdf mean`. At most one diagonal
and s other entries per row are charged the full unit error. -/
theorem EndpointRates.population_cdf_mean (h : EndpointRates A l) (x : ℝ) :
    Tendsto (fun t ↦ ∫ Y, empiricalCDF ((A.law t).populationScores Y)
      (x * √(A.law t).v₀) ∂(A.law t).P) l (𝓝 (cdf (gaussianReal 0 1) x)) := by
  obtain ⟨K, hK, hk⟩ := b.population_null_cdf
  have hd : Tendsto (fun t ↦ (A.d t : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.outcomes
  have hn : Tendsto (fun t ↦ (A.n t : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.units
  have he := ((tendsto_sqrt_atTop.comp hd).const_div_atTop K).add
    (h.sparse.add (hn.const_div_atTop 1))
  simp only [Function.comp_apply, zero_add] at he
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ he
  filter_upwards [h.outcomes.eventually (eventually_gt_atTop 0)] with t ht
  let M := A.law t
  let : NeZero (A.n t) := ⟨by have := M.three_le; omega⟩
  rw [Real.norm_eq_abs, ← add_div]
  simpa only [Fintype.card_fin] using empiricalCDF_mean_error
    (X := M.populationScores) (μ := M.P) (x := x * √M.v₀) (e := K / √(A.d t))
    (fun i j ↦ M.units.mat i j) M.sparse M.measurable_populationScores
    (show cdf (gaussianReal 0 1) x ∈ Set.Icc (0 : ℝ) 1 from
      ⟨cdf_nonneg _ _, cdf_le_one _ _⟩) (by positivity) (fun i k hz ↦ hk M ht i k hz x)

/-- With four zero cross covariances the two Gram entries are
independent. The cutoff may vary with the law. -/
theorem Model.population_cdf_variance (M : Model b n d s) (x : ℝ) :
    Var[fun Y ↦ empiricalCDF (M.populationScores Y) x; M.P] ≤
      4 * ((s : ℝ) + 1) / n := by
  let : NeZero n := ⟨by have := M.three_le; omega⟩
  have h := M.population_regression.1.variance_gram_empiricalCDF
    M.measurable_populationOracle M.sparse (f := fun a ↦ a / d) (by fun_prop) x
  rw [Fintype.card_fin] at h
  exact h

theorem EndpointRates.population_cdf_variance (h : EndpointRates A l) (x : ℝ) :
    Tendsto (fun t ↦ Var[fun Y ↦ empiricalCDF ((A.law t).populationScores Y)
      (x * √(A.law t).v₀); (A.law t).P]) l (𝓝 0) := by
  have hn : Tendsto (fun t ↦ (A.n t : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.units
  have he := (h.sparse.add (hn.const_div_atTop 1)).const_mul 4
  rw [zero_add, mul_zero] at he
  refine squeeze_zero (fun _ ↦ variance_nonneg _ _) (fun t ↦ ?_) he
  rw [← add_div, ← mul_div_assoc]
  exact (A.law t).population_cdf_variance _

end TMO
