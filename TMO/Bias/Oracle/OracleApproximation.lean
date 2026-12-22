/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.Oracle.OracleComparison
public import TMO.Bias.Decomposition.BiasReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oracle approximation for Lemma 4.2

Combine the two terms of `eq: part i break`. The constant is chosen
before the sample dimensions, data law, ordered pair and threshold.
-/

@[expose] public section
open ELU Filter Real
open scoped Topology
namespace TMO

variable {b : Bounds} {T : Type*} {A : ModelArray b T} {l : Filter T} {η H : ℝ}

/-- Part (i) of `lem: decomposition approximation`. The common null tail
cancels exactly. The weak inequalities include zero and both endpoints. -/
theorem Bounds.oracle_approximation (b : Bounds) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n d s : ℕ} (M : Model b n d s), 0 < d →
      M.smallCentering → M.OracleApproximation K := by
  obtain ⟨B, hb, hB⟩ := berryEsseen.{0}
  have hc := b.lower
  have hC := b.upper
  have hf := b.ratioFloor_pos
  refine ⟨128 * B * (b.C / b.c) + 2 * (b.locationError + b.scaleError), ?_, ?_⟩
  · unfold locationError scaleError blockError
    positivity
  intro n d s M hd hv i k δ _
  have hp := M.target_pos
  rw [Model.oracleQ, Model.Q, sub_sub_sub_cancel_right]
  refine (abs_sub_le _ (gaussianTail δ (M.oracleMean i k) (M.oracleVar i k)) _).trans ?_
  rw [add_mul]
  apply add_le_add _ (M.oracle_gaussian_comparison hd hv i k δ)
  refine (M.oracle_normal_error hB hb.le hd hv i k δ).trans ?_
  rw [← mul_one_div (128 * B * (b.C / b.c)) (√d)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- Eventual smallness follows from the target variance bound alone. -/
theorem Growth.smallCentering (h : Growth A l) : ∀ᶠ t in l, (A.law t).smallCentering := by
  have he := h.target_zero.const_mul (2 * b.C + 1)
  rw [mul_zero] at he
  exact (he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
    fun _ hh ↦ hh.le

/-- The oracle estimate along any growing array. -/
theorem Growth.oracle_approximation (h : Growth A l) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in l, (A.law t).OracleApproximation K := by
  obtain ⟨K, hk, ha⟩ := b.oracle_approximation
  refine ⟨K, hk, ?_⟩
  filter_upwards [h.outcomes.eventually (eventually_gt_atTop 0), h.smallCentering]
    with t hd hv
  exact ha _ hd hv

/-- Only part (ii), the signed correction for feasible residualization,
remains as an input to this implication. -/
theorem BiasRates.bias_of_correction (h : BiasRates A l η) (hη : 0 ≤ η)
    (hH : 0 ≤ H) (hc : ∀ᶠ t in l, (A.law t).FeasibleCorrection η H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in l, ∀ δ ∈ (A.law t).thresholds η,
      |((A.law t).bias δ - (A.law t).B δ) / (A.law t).V| ≤ K * (A.law t).biasRate η := by
  obtain ⟨K, hK, ha⟩ := h.toGrowth.oracle_approximation
  have := b.upper
  exact ⟨b.preCorrection K + 2 * H, by unfold Bounds.preCorrection; positivity,
    h.bias_of_components hη hK hH ha hc⟩

end TMO
