/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.Selector.OutcomeOrder
public import TMO.Regret.OracleBank.BankRateBounds
public import TMO.Variance.ConditionalMean.ConditionalMeanBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional mean of the feasible minus population difference

Apply the conditional mean argument in the proof of Lemma 4.3. The
zero-exponent case gives a bound at every nonnegative threshold, including
thresholds selected using a different designation of the primary outcome.
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Filter Real
namespace TMO
variable {b : Bounds} {n d s : ℕ} {M : Model b n d s} {δ : ℝ}
  {T : Type*} {A : ModelArray b T} {l : Filter T}

theorem Model.withPrimary_preserving (M : Model b n d s) (j : Fin (d + 1)) :
    MeasurePreserving (orderedData j) M.P (M.withPrimary j).P :=
  ⟨(orderedData j).measurable,rfl⟩

theorem Model.bankEstimate_lp (M : Model b n d s) (j : Fin (d + 1)) (δ : ℝ) :
    MemLp (M.bankEstimate j δ) 2 M.P := by
  have h := ((M.withPrimary j).memLp_populationEstimate δ).comp_measurePreserving
    (M.withPrimary_preserving j)
  simpa only [Function.comp_def, M.populationEstimate_ordered] using h

theorem VarianceRegime.withPrimary (h : VarianceRegime M) (j : Fin (d + 1)) :
    VarianceRegime (M.withPrimary j) :=
  ⟨⟨h.outcomes, h.log, h.centering, h.transport, h.series⟩, h.gap, h.squareSeries,
    h.smallTarget, h.smallProduct⟩

theorem BankRegime.withPrimary (h : BankRegime M) (j : Fin (d + 1)) :
    BankRegime (M.withPrimary j) :=
  ⟨⟨h.outcomes, h.log, h.centering, h.transport, h.series⟩, h.dimension, h.target, h.rate,
    h.rowTail⟩

theorem Model.zero_exponent (M : Model b n d s) (hδ : 0 ≤ δ) : δ ∈ M.thresholds 0 :=
  ⟨hδ, fun _ _ _ ↦ by rw [Real.rpow_zero]; exact measureReal_le_one⟩

/-- Absorb the three terms in the conditional mean rate. -/
theorem BankRegime.mean_rate (h : BankRegime M) :
    1 / √d + (s : ℝ) * √d / n +
      M.V ^ (1 + (0 : ℝ)) * (d * log M.V⁻¹ + log M.V⁻¹ ^ 2) ≤ 4 * M.regretRate := by
  rw [add_zero, rpow_one, mul_add]
  obtain ⟨hr,ht,hu,hs⟩ := M.regret_controls h.log
  have hv := M.target_pos
  have h1 := (div_le_div_of_nonneg_right h.log (sqrt_nonneg _)).trans hu
  have h2 := M.regret_controls_bias h.log h.target (show 0 ≤ (0 : ℝ) from le_rfl)
  rw [add_zero, rpow_one] at h2
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.outcomes
  have hl : log M.V⁻¹ ^ 2 ≤ log M.V⁻¹ ^ 3 := pow_le_pow_right₀ h.log (by decide)
  have h3 := (mul_le_mul (le_mul_of_one_le_left hv.le hd) hl (sq_nonneg _) (by positivity)).trans ht
  nlinarith only [h1,h2,h3,hs,mul_le_mul_of_nonneg_right h.rate hr]

/-- The multiplier precedes the model, the primary outcome and the cutoff. -/
theorem Bounds.transfer_mean (b : Bounds) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n d s : ℕ} (M : Model b n d s), BankRegime M → VarianceRegime M →
      ∀ j : Fin (d + 1), ∀ δ : ℝ, 0 ≤ δ →
        let N := M.withPrimary j
        lpNorm (N.feasibleMean δ - N.populationMean δ) 2 N.P ≤ K * M.V * M.regretRate := by
  obtain ⟨C,hc,h⟩ := b.conditional_mean_bound
  refine ⟨4 * C, by positivity, ?_⟩
  intro n d s M hb hv j δ hd
  have he := h (M.withPrimary j) (hv.withPrimary j) zero_le_one
    ((M.withPrimary j).zero_exponent hd)
  have hp := M.target_pos
  refine he.trans ?_
  rw [M.withPrimary_target]
  exact (mul_le_mul_of_nonneg_left hb.mean_rate (by positivity : 0 ≤ C * M.V)).trans_eq (by ring)

/-- Equality of mean squared errors under the reordering. -/
theorem Model.ordered_error_sq (M : Model b n d s) (j : Fin (d + 1)) (δ : ℝ) :
    (∫ Y, (estimate Y j δ - M.bankEstimate j δ Y) ^ 2 ∂M.P) =
      ∫ Y, (estimate Y 0 δ - (M.withPrimary j).populationEstimate δ Y) ^ 2
        ∂(M.withPrimary j).P := by
  let N := M.withPrimary j
  have hi : Integrable (fun Y ↦ (estimate Y 0 δ - N.populationEstimate δ Y) ^ 2) N.P :=
    ((N.memLp_estimate 0 δ).sub (N.memLp_populationEstimate δ)).integrable_sq
  have ht := integral_map (M.withPrimary_preserving j).aemeasurable
    (show AEStronglyMeasurable (fun Y ↦ (estimate Y 0 δ - N.populationEstimate δ Y) ^ 2)
      (M.P.map (orderedData j)) from hi.aestronglyMeasurable)
  simpa only [N, estimate_ordered, M.populationEstimate_ordered] using! ht.symm

end TMO
