/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.Decomposition.BiasComponents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction of Lemma 4.2 to its two decomposition estimates

The constants in these estimates determine the constant in the
conclusion uniformly over the specified set of thresholds.
-/

@[expose] public section
open Filter Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {T : Type*} {A : ModelArray b T} {l : Filter T}
  (M : Model b n d s) {K H η : ℝ}

/-- Finite comparison, using the eventual logarithmic inequality explicitly. -/
theorem Model.bias_of_components (hd : 1 ≤ d) (hv : 0 ≤ log M.V⁻¹)
    (hl : M.V ^ (1 + η) * log M.V⁻¹ ^ 2 ≤ d * M.V ^ (1 + η) * log M.V⁻¹ + 1 / √d)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (ha : M.OracleApproximation K)
    (hc : M.FeasibleCorrection η H) :
    ∀ δ ∈ M.thresholds η,
      |(M.bias δ - M.B δ) / M.V| ≤ (b.preCorrection K + 2 * H) * M.biasRate η := by
  intro δ hδ
  have hp := M.target_pos
  have hb : 0 ≤ b.preCorrection K := by
    have := b.upper
    unfold Bounds.preCorrection
    positivity
  have hr : 1 / √d + s * √d / n ≤ M.biasRate η := by
    rw [biasRate, add_assoc]
    exact le_add_of_nonneg_left (by positivity)
  have ht := (M.bias_pre_correction hd hK ha δ hδ.1).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hp.le) hb)
  have hs := (hc δ hδ).trans (mul_le_mul_of_nonneg_left (M.correction_rate_le hl) hH)
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc
    _ ≤ |M.bias δ - M.B δ - M.correction δ| + |M.correction δ| := by
      simpa only [sub_zero] using abs_sub_le (M.bias δ - M.B δ) (M.correction δ) 0
    _ ≤ _ := (add_le_add ht hs).trans_eq (by ring)

/-- Conditional uniform bound. Both parts of
`lem: decomposition approximation` remain explicit premises. -/
theorem BiasRates.bias_of_components (h : BiasRates A l η) (hη : 0 ≤ η)
    (hK : 0 ≤ K) (hH : 0 ≤ H)
    (ha : ∀ᶠ t in l, (A.law t).OracleApproximation K)
    (hc : ∀ᶠ t in l, (A.law t).FeasibleCorrection η H) :
    ∀ᶠ t in l, ∀ δ ∈ (A.law t).thresholds η,
      |((A.law t).bias δ - (A.law t).B δ) / (A.law t).V| ≤
        (b.preCorrection K + 2 * H) * (A.law t).biasRate η := by
  filter_upwards [h.outcomes.eventually (eventually_ge_atTop 1),
    h.toGrowth.log_target.eventually (eventually_ge_atTop 0),
    h.toGrowth.log_sq_absorption hη, ha, hc] with t hd hv hl ht hs
  exact (A.law t).bias_of_components hd hv hl hK hH ht hs

end TMO
