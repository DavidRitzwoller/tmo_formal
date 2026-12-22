/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Matrices.LayerCovariance
public import ELU.Probability.Resampling.LayerTelescoping
public import TMO.Minimax.MatchingExperiment.MatchingBackground

/-!
# Product comparison for independent matching layers

Fix all other layers in each comparison. A common lower spectral
bound on the remaining covariance makes the same one-layer cost
available at every replacement.
-/

@[expose] public section
open MeasureTheory Finset Real Matrix Function
open scoped BigOperators
open ELU
namespace TMO

variable {D J R S : Type*} {n L : ℕ} [Fintype D] [Fintype J]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
  {x : S → ℝ} {p₀ p₁ : PMF S} {θ b : ℝ}

theorem residualLayer_lower (hθ : 0 ≤ θ) (w : J → ℝ) (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1)
    (v : J → Pairing R (Fin n)) :
    SpectralLower (layerCov residualMatch θ w v) (1 - Fintype.card J * θ) :=
  layerCov_lower _ _ _ _ residualMatch_hermitian residualMatch_bound hθ hw

theorem matchingLayers_common [DecidableEq J] (R : Type*) [Fintype R] [LinearOrder R]
    [Nonempty (Pairing R (Fin n))]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    (hm : MatchedMoments L x p₀.toMeasure p₁.toMeasure) (hL : 1 ≤ L)
    (hn : 1 < n) (hθ : 0 ≤ θ) (hb : 0 < b) (hb' : b ≤ 1 - Fintype.card J * θ)
    (ht : |θ / b| ≤ 1) (hs : |θ / b| * √(8 * Fintype.card D) ≤ 1 / 2)
    {A : Set (D → Fin n → ℝ)} (ha : MeasurableSet A) :
    let F (u : J → S) (v : J → Pairing R (Fin n)) :=
      (centeredArrayLaw D (C + layerCov residualMatch θ (x ∘ u) v)).real A
    |(∫ u, 𝔼 v, F u v ∂Measure.pi (fun _ ↦ p₁.toMeasure)) -
      ∫ u, 𝔼 v, F u v ∂Measure.pi (fun _ ↦ p₀.toMeasure)| ≤
        Fintype.card J * matchingCost n (Fintype.card D) L (θ / b) := by
  classical
  intro F
  refine layer_telescoping p₀.toMeasure p₁.toMeasure F (fun i u v ↦ ?_)
  let w := update (x ∘ u) i 0
  let B := C + layerCov residualMatch θ w v
  have hw (j : J) : w j ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hj : j = i
    · simp [w, hj]
    · rw [show w j = x (u j) from update_of_ne hj _ _]
      exact hm.range _
  have hp : (B - b • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [show B = C + layerCov residualMatch θ w v from rfl, add_sub_assoc]
    exact hC.add ((residualLayer_lower hθ w hw v).sub_identity_psd hb')
  have he (a : S) (e : Pairing R (Fin n)) :
      F (update u i a) (update v i e) =
        (centeredArrayLaw D (B + (θ * x a) • residualMatch e)).real A := by
    have hc : x ∘ update u i a = update (x ∘ u) i (x a) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    unfold F
    rw [hc, layerCov_update, ← add_assoc]
  simp only [he]
  exact matching_background R hm hL hn hb hp ht hs ha

theorem matchingLayers_event [DecidableEq J] (R : Type*) [Fintype R] [LinearOrder R]
    [Nonempty (Pairing R (Fin n))]
    (hm : MatchedMoments L x p₀.toMeasure p₁.toMeasure) (hL : 1 ≤ L)
    (hn : 1 < n) (hθ : 0 ≤ θ) (hb : 0 < b) (hb' : b ≤ 1 - Fintype.card J * θ)
    (ht : |θ / b| ≤ 1) (hs : |θ / b| * √(8 * Fintype.card D) ≤ 1 / 2)
    {A : Set (D → Fin n → ℝ)} (ha : MeasurableSet A) :
    let F (u : J → S) (v : J → Pairing R (Fin n)) :=
      (centeredArrayLaw D (layerCov residualMatch θ (x ∘ u) v)).real A
    |(∫ u, 𝔼 v, F u v ∂Measure.pi (fun _ ↦ p₁.toMeasure)) -
      ∫ u, 𝔼 v, F u v ∂Measure.pi (fun _ ↦ p₀.toMeasure)| ≤
        Fintype.card J * matchingCost n (Fintype.card D) L (θ / b) := by
  simpa only [zero_add] using matchingLayers_common R (J := J)
    (C := 0) PosSemidef.zero hm hL hn hθ hb hb' ht hs ha

end TMO
