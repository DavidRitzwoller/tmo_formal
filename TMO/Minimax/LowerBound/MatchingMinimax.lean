/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Decision.LabelTesting
public import TMO.Minimax.MatchingExperiment.RestrictedExperiment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite minimax bound for the matching experiment

The target is the variance of a sample average. Restricting the
underlying matching to all but one vertex loses a factor (n-1)/n
in the slope, uniformly in the unknown matching.
-/

@[expose] public section
open MeasureTheory Real
open ELU
namespace TMO

variable {n N s L : ℕ} (f : Fin n ↪ Fin N)
  (R D : Type*) [Finite R] [LinearOrder R] [Fintype D] [Nonempty D]
  [Nonempty (Pairing R (Fin N))] {θ b : ℝ}

noncomputable def matchingTarget {R S D J : Type*} [Fintype J] (θ : ℝ) (x : S → ℝ)
    (q : MatchingPoint J R S D N) :=
  (∑ i, ∑ k, restrictedMatchingCov f θ (x ∘ q.1.1) q.1.2 i k) / (n : ℝ) ^ 2

theorem matchingTarget_affine {R S D : Type*} {x : S → ℝ} (hs : 0 < s) (hN : N ≤ n + 1)
    (q : MatchingPoint (Fin s) R S D N) :
    matchingTarget f θ x q = 1 / n + ((2 * (n : ℝ) - N) * θ * s / n ^ 2) *
      ((∑ j, x (q.1.1 j)) / s) := by
  rw [matchingTarget, restrictedMatchingCov_total f _ _ _ hN]
  simp only [Function.comp_apply]
  by_cases hn : n = 0
  · simp [hn]
  field_simp

theorem matching_minimax (hn : 2 ≤ n) (hN : N ≤ n + 1) (hs : 0 < s) (hL : 1 ≤ L)
    (hθ : 0 < θ) (hb : 0 < b) (hb' : b ≤ 1 - s * θ) (ht : |θ / b| ≤ 1)
    (hd : |θ / b| * √(8 * Fintype.card D) ≤ 1 / 2)
    (ha : matchingDistance N (Fintype.card D) s L (θ / b) ≤ 1 / 4)
    (he : 16 * (L : ℝ) ^ 4 / s ≤ 1 / 8) :
    let x : Fin (L + 1) → ℝ := fun i ↦ lobatto L i
    ENNReal.ofReal ((s * θ) / (64 * (L : ℝ) ^ 2)) ≤ minimaxRMSE
      (fun q : MatchingPoint (Fin s) R (Fin (L + 1)) D N ↦ restrictedMatchingLaw f θ x q)
      (matchingTarget f θ x) := by
  let x : Fin (L + 1) → ℝ := fun i ↦ lobatto L i
  let := Fintype.ofFinite R
  let : MeasurableSpace (Pairing R (Fin N)) := ⊤
  let : MeasurableSingletonClass (Pairing R (Fin N)) := ⟨fun _ ↦ trivial⟩
  have hnN : n ≤ N := by simpa using Fintype.card_le_of_injective f f.injective
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (N : ℝ) ≤ n + 1 := by exact_mod_cast hN
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  have hlow : (n : ℝ) / 2 ≤ 2 * n - N := by linarith
  have hpos : 0 < 2 * (n : ℝ) - N := by linarith
  have hsc : Fintype.card (Fin s) * θ < 1 := by rw [Fintype.card_fin]; linarith
  have hB : (2 * (n : ℝ) - N) * θ * s / n ^ 2 ≤ 1 / n := by
    field_simp
    calc
      _ ≤ (n : ℝ) * θ * s := by gcongr; linarith
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (show s * θ ≤ 1 by linarith) hn0.le]
  obtain ⟨p₀,p₁,hm⟩ := lobatto_pair hL
  let P : MatchingPoint (Fin s) R (Fin (L + 1)) D N → Measure (D → Fin n → ℝ) :=
    restrictedMatchingLaw f θ x
  have hP : ∀ q, IsProbabilityMeasure (P q) :=
    restrictedMatchingLaw_probability f hθ.le hsc hm.range
  have hν := meanPrior_probability D N ((Fintype.card D : ℝ) ^ 2)
  have htest := hm.label_relative (P := P) (F := matchingTarget f θ x) hL hs
    (meanPrior D N (Fintype.card D ^ 2))
    (fun _ hU ↦ restrictedMatchingLaw_measurable f hθ.le hsc hm.range hU)
    (by positivity) (by positivity) hB (matchingTarget_affine f hs hN)
    (fun _ hU ↦ by
      simpa only [Fintype.card_fin, matchingPrior, P, x] using
        restrictedMatchingPrior_event (R := R) (J := Fin s) f hm hL (by omega) hθ.le hb
          (by simpa using hb') ht hd hU)
    ha he
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) htest
  have : 0 < L := hL
  field_simp
  nlinarith only [hlow]

end TMO
