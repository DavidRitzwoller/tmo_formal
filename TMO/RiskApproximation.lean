/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import TMO.BiasApproximation
public import TMO.StandardDeviationBound

/-!
# Theorem 4.1. Risk approximation

Use `eq: risk approximation reduction` and the two uniform bounds.
The same threshold is used in the estimator and in the bias approximation.
-/

@[expose] public section
open Filter
namespace TMO

/-- Threshold-wise form with a common constant. -/
theorem risk_approximation_uniform (b : Bounds) (η : ℝ) (h0 : 0 < η) (h1 : η ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Type*} {A : ModelArray b T} {l : Filter T},
      BiasRates A l η → ∀ᶠ t in l, ∀ δ ∈ (A.law t).thresholds η,
        |(A.law t).risk δ - |(A.law t).B δ| / (A.law t).V| ≤ K * (A.law t).riskRate η := by
  obtain ⟨C,hC,hb⟩ := bias_approximation_uniform b η h0.le h1
  obtain ⟨D,hD,hs⟩ := standard_deviation_bound_uniform b η h0 h1
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro T A l h
  filter_upwards [hb h, hs h, h.first.eventually (gt_mem_nhds zero_lt_one),
    h.second.eventually (gt_mem_nhds zero_lt_one)] with t hu hv hd he
  exact (A.law t).risk_of_bias_sd η C D hC hd.le he.le hu hv

/-- Theorem 4.1, `thm: risk approximation`. -/
theorem risk_approximation (b : Bounds) (η : ℝ) (h0 : 0 < η) (h1 : η ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Type*} {A : ModelArray b T} {l : Filter T},
      BiasRates A l η → ∀ᶠ t in l,
        sSup ((fun δ ↦ |(A.law t).risk δ - |(A.law t).B δ| / (A.law t).V|) ''
          (A.law t).thresholds η) ≤ K * (A.law t).riskRate η := by
  obtain ⟨K,hK,hu⟩ := risk_approximation_uniform b η h0 h1
  refine ⟨K,hK,?_⟩
  intro T A l h
  filter_upwards [hu h, h.outcomes.eventually (eventually_ge_atTop 2)] with t ht hd
  have hn := ((A.law t).reparametrization_ray (A.law t).three_le hd h0.le).1
  apply csSup_le (hn.image _)
  rintro _ ⟨δ,hδ,rfl⟩
  exact ht δ hδ

end TMO
