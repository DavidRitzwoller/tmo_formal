/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import TMO.Variance.VarianceNormalization
public import TMO.Reparametrization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 4.3. Standard deviation bound

Use the population, conditional mean and expected conditional variance
bounds in the order of `eq: variance component reduction`.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Real
namespace TMO

/-- Finite bound at an arbitrary threshold of the prescribed ray. -/
theorem Bounds.standard_deviation (b : Bounds) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n d s : ℕ} (M : Model b n d s), VarianceRegime M →
      ∀ {η δ : ℝ}, 0 < η → η ≤ 1 → δ ∈ M.thresholds η →
        d * M.V ^ (1 + η) * log M.V⁻¹ ≤ 1 → s * √d / n ≤ 1 →
        √(Var[fun Y ↦ estimate Y 0 δ; M.P]) / M.V ≤ K * M.riskRate η := by
  obtain ⟨C,hC,hm⟩ := b.conditional_mean_bound
  refine ⟨√(2 * b.populationConstant) + 2 * C + √b.conditionalVarianceConstant,
    by positivity, ?_⟩
  intro n d s M h η δ h0 h1 hδ hd hs
  have hv := M.target_pos
  have hi := M.normalized_population h h1 hδ
  have hj := M.normalized_conditional h h0.le h1 hδ
  have hk : lpNorm (M.feasibleMean δ - M.populationMean δ) 2 M.P / M.V ≤
      2 * C * M.riskRate η := by
    rw [div_le_iff₀ hv]
    exact (hm M h h1 hδ).trans ((mul_le_mul_of_nonneg_left
      (M.conditional_mean_rate h h0.le hd hs) (mul_nonneg hC hv.le)).trans_eq (by ring))
  have ha : √(s * √d / n) + M.V ^ (η / 2) ≤ M.riskRate η := by
    unfold Model.riskRate
    linarith only [Real.sqrt_nonneg (d * M.V ^ (1 + η) * log M.V⁻¹), show 0 ≤ 1 / √d by positivity]
  have hb : M.V ^ (η / 2) + √(s * √d / n) + √(d * M.V ^ (1 + η) * log M.V⁻¹) ≤
      M.riskRate η := by
    unfold Model.riskRate
    linarith only [show 0 ≤ 1 / √d by positivity]
  refine (div_le_div_of_nonneg_right (M.variance_reduction δ) hv.le).trans ?_
  rw [add_div, add_div, add_mul, add_mul]
  exact add_le_add (add_le_add (hi.trans (mul_le_mul_of_nonneg_left ha (sqrt_nonneg _))) hk)
    (hj.trans (mul_le_mul_of_nonneg_left hb (sqrt_nonneg _)))

/-- Uniform in the threshold, with the comparison constant chosen before
the array of laws and the filter describing joint growth. -/
theorem standard_deviation_bound_uniform (b : Bounds) (η : ℝ) (h0 : 0 < η) (h1 : η ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Type*} {A : ModelArray b T} {l : Filter T},
      BiasRates A l η → ∀ᶠ t in l, ∀ δ ∈ (A.law t).thresholds η,
        √(Var[fun Y ↦ estimate Y 0 δ; (A.law t).P]) / (A.law t).V ≤
          K * (A.law t).riskRate η := by
  obtain ⟨K,hK,hu⟩ := b.standard_deviation
  refine ⟨K,hK,?_⟩
  intro T A l h
  filter_upwards [h.variance_regime h1, h.first.eventually (gt_mem_nhds zero_lt_one),
    h.second.eventually (gt_mem_nhds zero_lt_one)] with t hv hd hs δ hδ
  exact hu (A.law t) hv h0 h1 hδ hd.le hs.le

/-- Lemma 4.3, `lem: variance bound`, display `eq: std bound`. -/
theorem standard_deviation_bound (b : Bounds) (η : ℝ) (h0 : 0 < η) (h1 : η ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : Type*} {A : ModelArray b T} {l : Filter T},
      BiasRates A l η → ∀ᶠ t in l,
        sSup ((fun δ ↦ √(Var[fun Y ↦ estimate Y 0 δ; (A.law t).P]) / (A.law t).V) ''
          (A.law t).thresholds η) ≤ K * (A.law t).riskRate η := by
  obtain ⟨K,hK,hu⟩ := standard_deviation_bound_uniform b η h0 h1
  refine ⟨K,hK,?_⟩
  intro T A l h
  filter_upwards [hu h, h.outcomes.eventually (eventually_ge_atTop 2)] with t ht hd
  have hn := ((A.law t).reparametrization_ray (A.law t).three_le hd h0.le).1
  apply csSup_le (hn.image _)
  rintro _ ⟨δ,hδ,rfl⟩
  exact ht δ hδ

end TMO
