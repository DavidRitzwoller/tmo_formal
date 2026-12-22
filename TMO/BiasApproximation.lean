/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import TMO.Bias.Residualization.FeasibleCorrection
public import TMO.Bias.Oracle.OracleApproximation
public import TMO.Reparametrization

/-!
# Lemma 4.2. Bias approximation

The constant is chosen before the array. The eventual bound holds
for all thresholds in the exact ray from the primary screening law.
-/

@[expose] public section
open Filter Real
namespace TMO

/-- The uniform form of `eq: bias approximation` before taking the supremum. -/
theorem bias_approximation_uniform (b : Bounds) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Type*} {A : ModelArray b T} {l : Filter T},
      BiasRates A l η → ∀ᶠ t in l, ∀ δ ∈ (A.law t).thresholds η,
        |((A.law t).bias δ - (A.law t).B δ) / (A.law t).V| ≤ K * (A.law t).biasRate η := by
  obtain ⟨K,hK,ha⟩ := b.oracle_approximation
  obtain ⟨H,hH,hc⟩ := b.feasible_correction
  have := b.upper
  refine ⟨b.preCorrection K + 2 * H, by unfold Bounds.preCorrection; positivity, ?_⟩
  intro T A l h
  apply h.bias_of_components h0 hK hH
  · filter_upwards [h.correction_regime h1] with t ht
    exact ha _ ht.outcomes ht.small
  · filter_upwards [h.correction_regime h1] with t ht
    exact hc _ ht η h0 h1

/-- Lemma 4.2, `lem: bias decomposition`. This is the supremum of the
absolute relative bias error on the entire selected threshold set. -/
theorem bias_approximation (b : Bounds) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Type*} {A : ModelArray b T} {l : Filter T},
      BiasRates A l η → ∀ᶠ t in l,
        sSup ((fun δ ↦ |((A.law t).bias δ - (A.law t).B δ) / (A.law t).V|) ''
          (A.law t).thresholds η) ≤ K * (A.law t).biasRate η := by
  obtain ⟨K,hK,hb⟩ := bias_approximation_uniform b η h0 h1
  refine ⟨K,hK,?_⟩
  intro T A l h
  filter_upwards [hb h, h.outcomes.eventually (eventually_ge_atTop 2)] with t ht hd
  have hn := ((A.law t).reparametrization_ray (A.law t).three_le hd h0).1
  apply csSup_le (hn.image _)
  rintro _ ⟨δ,hδ,rfl⟩
  exact ht δ hδ

end TMO
