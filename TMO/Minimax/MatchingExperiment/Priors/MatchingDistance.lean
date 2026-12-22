/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.MatchingExperiment.Priors.MatchingPrior
import Mathlib.Tactic.Linarith

/-!
# Comparing the full observation laws under two matching priors

First replace the conditional constant variance under each prior.
With a common variance, the difference is bounded by changing the
weight distribution one layer at a time.
-/

@[expose] public section
open MeasureTheory Real Finset
open scoped BigOperators
open ELU
namespace TMO

noncomputable def matchingDistance (n m s L : ℕ) (t : ℝ) :=
  s * matchingCost n m L t + 2 * √(1 / (m : ℝ) ^ 3)

variable {J R S D : Type*} {n L : ℕ} [Fintype J] [DecidableEq J] [Fintype D] [Nonempty D]
  [Fintype R] [LinearOrder R] [Nonempty (Pairing R (Fin n))]
  [MeasurableSpace (Pairing R (Fin n))] [MeasurableSingletonClass (Pairing R (Fin n))]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
  {x : S → ℝ} {p₀ p₁ : PMF S} {θ b : ℝ}

theorem matchingPrior_event (hm : MatchedMoments L x p₀.toMeasure p₁.toMeasure)
    (hL : 1 ≤ L) (hn : 1 < n) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hb' : b ≤ 1 - Fintype.card J * θ) (ht : |θ / b| ≤ 1)
    (hs : |θ / b| * √(8 * Fintype.card D) ≤ 1 / 2)
    {E : Set (D → Fin n → ℝ)} (he : MeasurableSet E) :
    |(∫ q, (matchingLaw θ x q).real E ∂matchingPrior J R D n p₁) -
      ∫ q, (matchingLaw θ x q).real E ∂matchingPrior J R D n p₀| ≤
        matchingDistance n (Fintype.card D) (Fintype.card J) L (θ / b) := by
  let P (p : PMF S) := ∫ q, (matchingLaw θ x q).real E ∂matchingPrior J R D n p
  let Q (p : PMF S) := ∫ u, 𝔼 v : J → Pairing R (Fin n), matchingReference θ x E u v
    ∂Measure.pi (fun _ ↦ p.toMeasure)
  have hk : Fintype.card J * θ < 1 := by linarith
  have hp (p : PMF S) : |P p - Q p| ≤ √(1 / (Fintype.card D : ℝ) ^ 3) :=
    matchingPrior_reference hθ hk (by omega) hm.range p he
  have hD : 1 ≤ (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos (α := D)
  have hC := (meanProjection_psd n).smul
    (sub_nonneg.mpr (show 1 ≤ (Fintype.card D : ℝ) ^ 2 from one_le_pow₀ hD))
  have hq : |Q p₁ - Q p₀| ≤ Fintype.card J * matchingCost n (Fintype.card D) L (θ / b) :=
    matchingLayers_common R hC hm hL hn hθ hb hb' ht hs he
  change |P p₁ - P p₀| ≤ _
  unfold matchingDistance
  have h₀ := hp p₀
  rw [abs_sub_comm] at h₀
  linarith only [abs_sub_le (P p₁) (Q p₁) (P p₀), abs_sub_le (Q p₁) (Q p₀) (P p₀),
    hp p₁, h₀, hq]

end TMO
