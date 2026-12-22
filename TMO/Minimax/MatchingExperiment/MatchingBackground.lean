/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.MatchingExperiment.MatchingExperiment
public import ELU.Probability.Distributions.MixtureComparison
public import ELU.Probability.Gaussian.Perturbation.Smoothing.NoiseMoments
import Mathlib.Tactic.FieldSimp

/-!
# A common background covariance for one matching layer

Split off b times the identity. Conditional on the independent
Gaussian remainder, apply the white-noise bound to the translated
and rescaled test. This needs only a lower spectral bound on the
background covariance.
-/

@[expose] public section
open MeasureTheory Real Finset Matrix
open scoped BigOperators
open ELU
namespace TMO

variable {D R S : Type*} {n L : ℕ} [Fintype D] [MeasurableSpace S]
  [MeasurableSingletonClass S] [Finite S]
  {x : S → ℝ} {p₀ p₁ : PMF S} {θ b : ℝ} {B : Matrix (Fin n) (Fin n) ℝ}

theorem matching_background (R : Type*) [Fintype R] [LinearOrder R]
    [Nonempty (Pairing R (Fin n))]
    (hm : MatchedMoments L x p₀.toMeasure p₁.toMeasure) (hL : 1 ≤ L)
    (hn : 1 < n) (hb : 0 < b) (hp : (B - b • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (ht : |θ / b| ≤ 1) (hs : |θ / b| * √(8 * Fintype.card D) ≤ 1 / 2)
    {A : Set (D → Fin n → ℝ)} (ha : MeasurableSet A) :
    |(𝔼 e : Pairing R (Fin n), ∫ i,
        (centeredArrayLaw D (B + (θ * x i) • residualMatch e)).real A ∂p₁.toMeasure) -
      (𝔼 e : Pairing R (Fin n), ∫ i,
        (centeredArrayLaw D (B + (θ * x i) • residualMatch e)).real A ∂p₀.toMeasure)| ≤
        matchingCost n (Fintype.card D) L (θ / b) := by
  let K := B - b • (1 : Matrix (Fin n) (Fin n) ℝ)
  let H (e : Pairing R (Fin n)) (i : S) := (θ / b * x i) • residualMatch e
  have hK := centeredArrayLaw_probability D K
  have hi (e : Pairing R (Fin n)) (i : S) :
      Integrable (smoothedEvent b A (H e i)) (centeredArrayLaw D K) := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_smoothedEvent ha b (H e i)).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (smoothedEvent_mem b A (H e i) z).1]
    exact (smoothedEvent_mem b A (H e i) z).2
  have he (e : Pairing R (Fin n)) (i : S) :
      (∫ z, smoothedEvent b A (H e i) z ∂centeredArrayLaw D K) =
        (centeredArrayLaw D (B + (θ * x i) • residualMatch e)).real A := by
    have hh : (1 + H e i).PosSemidef := by
      apply residualMatch_psd
      rw [abs_mul, abs_of_nonneg (hm.range i).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hm.range i).2).trans ht
    rw [mean_smoothedEvent ha hp hh hb.le]
    simp only [H, smul_add, smul_smul]
    rw [← add_assoc, sub_add_cancel, show b * (θ / b * x i) = θ * x i by field_simp]
  have hf := layer_average_compare p₀ p₁ hi (a := matchingCost n (Fintype.card D) L (θ / b))
    (fun z ↦ matchingExperiment_event R hm hL hn ht hs (measurableSet_noiseEvent ha b z))
  simpa only [he] using hf

end TMO
