/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.FlatArrayLaw
public import TMO.Minimax.MatchingExperiment.ResidualMatch
public import TMO.Minimax.MatchingExperiment.Coefficients.MatchingLaplace
public import ELU.Probability.Distributions.FiniteMixture
import Mathlib.Tactic.Ring

/-!
# The centered Gaussian experiment for one random matching

Conditional on the edge weight and the matching, the copies are
independent Gaussian vectors with a matching perturbation supported
on the complement of constants. The event bound is uniform in the
choice of measurable test.
-/

@[expose] public section
open MeasureTheory Finset Real Matrix
open scoped BigOperators
open ELU
namespace TMO

variable {R D S : Type*} {n L : ℕ} [Fintype R] [Fintype D] [LinearOrder R]
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Nonempty (Pairing R (Fin n))] {t : ℝ} {x : S → ℝ} {p₀ p₁ : PMF S}

noncomputable def matchingExperiment (R D : Type*) [Fintype R] [Fintype D] [LinearOrder R]
    (n : ℕ) [Nonempty (Pairing R (Fin n))] (x : S → ℝ) (p : PMF S) (t : ℝ) :=
  layerMixture p fun (e : Pairing R (Fin n)) i ↦
    flatArrayLaw D (1 + (t * x i) • residualMatch e)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem matchingExperiment_probability (p : PMF S) :
    IsProbabilityMeasure (matchingExperiment R D n x p t) :=
  layerMixture_probability p fun _ _ ↦ flatArrayLaw_probability _ _

theorem matchingExperiment_transform [DecidableEq D] (p : PMF S)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (ht : |t| ≤ 1) :
    MatchingLaplace R (arrayCopies D (centeringMatrix n)) x p t
      (matchingExperiment R D n x p t) := by
  intro z
  have hp (e : Pairing R (Fin n)) (i : S) :
      (1 + (t * x i) • residualMatch e).PosSemidef := by
    refine residualMatch_psd _ ?_
    rw [abs_mul, abs_of_nonneg (hx i).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hx i).2).trans ht
  rw [matchingExperiment, layerMixture_integral p (fun e i ↦ flatArrayLaw_integrable (hp e i) z)]
  refine expect_congr rfl fun e _ ↦ integral_congr_ae (.of_forall fun i ↦ ?_)
  dsimp only
  rw [flatArrayLaw_wick (hp e i), residualMatch_array]
  congr 1
  ring

noncomputable def matchingCost (n m L : ℕ) (t : ℝ) :=
  |t| / (L : ℝ) ^ 2 * (√((m : ℝ) * n) / (n - 1)) + (1 / 2 : ℝ) ^ L

theorem matchingExperiment_real (p : PMF S) {A : Set (D → Fin n → ℝ)} (ha : MeasurableSet A) :
    (matchingExperiment R D n x p t).real (Function.curry ⁻¹' A) =
      𝔼 e : Pairing R (Fin n), ∫ i,
        (centeredArrayLaw D (1 + (t * x i) • residualMatch e)).real A ∂p.toMeasure := by
  rw [matchingExperiment, layerMixture_real p (fun _ _ ↦ flatArrayLaw_probability _ _)
    (measurable_unflatten ha)]
  simp only [flatArrayLaw_real ha]

omit [Fintype S] in
theorem matchingExperiment_event [Finite S] (R : Type*) [Fintype R] [LinearOrder R]
    [Nonempty (Pairing R (Fin n))]
    (hm : MatchedMoments L x p₀.toMeasure p₁.toMeasure) (hL : 1 ≤ L)
    (hn : 1 < n) (ht : |t| ≤ 1) (hs : |t| * √(8 * Fintype.card D) ≤ 1 / 2)
    {A : Set (D → Fin n → ℝ)} (ha : MeasurableSet A) :
    |(𝔼 e : Pairing R (Fin n), ∫ i,
        (centeredArrayLaw D (1 + (t * x i) • residualMatch e)).real A ∂p₁.toMeasure) -
      (𝔼 e : Pairing R (Fin n), ∫ i,
        (centeredArrayLaw D (1 + (t * x i) • residualMatch e)).real A ∂p₀.toMeasure)| ≤
        matchingCost n (Fintype.card D) L t := by
  classical
  let := Fintype.ofFinite S
  let hp (p : PMF S) := matchingExperiment_probability (R := R) (D := D)
    (n := n) (x := x) (t := t) p
  have h (p : PMF S) := matchingExperiment_transform (R := R) (D := D)
    (n := n) p hm.range ht
  have hb := (h p₀).event (h p₁) hm hL (arrayCopies_center_bound D n)
    arrayCopies_center_sum (by simpa) hs (measurable_unflatten ha)
  rw [matchingExperiment_real _ ha, matchingExperiment_real _ ha, Fintype.card_fin] at hb
  exact hb

end TMO
