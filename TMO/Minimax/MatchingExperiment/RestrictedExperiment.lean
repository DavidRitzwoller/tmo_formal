/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.MatchingExperiment.Priors.MatchingDistance
public import TMO.Minimax.MatchingExperiment.MatchingPrincipal
public import ELU.Probability.Gaussian.Arrays.ShiftedRestriction

/-!
# Matching experiments with some rows unobserved

Event probabilities are evaluated on preimages under row selection.
The prior and its normalization use the original number of rows.
-/

@[expose] public section
open MeasureTheory
open ELU
namespace TMO

variable {J R S D : Type*} {n N L : ℕ} [Fintype J] [Fintype D]
  {x : S → ℝ} {θ b : ℝ} (f : Fin n ↪ Fin N)

noncomputable def restrictedMatchingLaw (θ : ℝ) (x : S → ℝ) (p : MatchingPoint J R S D N) :=
  shiftedArrayLaw (restrictedMatchingCov f θ (x ∘ p.1.1) p.1.2) p.2

theorem restrictedMatchingLaw_real (hθ : 0 ≤ θ) (hs : Fintype.card J * θ < 1)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (p : MatchingPoint J R S D N)
    {E : Set (D → Fin n → ℝ)} (he : MeasurableSet E) :
    (restrictedMatchingLaw f θ x p).real E = (matchingLaw θ x p).real (selectRows f ⁻¹' E) :=
  shiftedArrayLaw_restrict_real (matchingCov_psd hθ hs (fun j ↦ hx (p.1.1 j)) p.1.2) p.2 f he

theorem restrictedMatchingLaw_probability (hθ : 0 ≤ θ) (hs : Fintype.card J * θ < 1)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (p : MatchingPoint J R S D N) :
    IsProbabilityMeasure (restrictedMatchingLaw f θ x p) := by
  have h := (matchingCov_psd hθ hs (fun j ↦ hx (p.1.1 j)) p.1.2).submatrix f
  have : ProbabilityTheory.IsGaussian (restrictedMatchingLaw f θ x p) :=
    shiftedArrayLaw_gaussian h p.2
  infer_instance

variable [MeasurableSpace (Pairing R (Fin N))] [MeasurableSingletonClass (Pairing R (Fin N))]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]

theorem restrictedMatchingLaw_measurable [Finite R] (hθ : 0 ≤ θ) (hs : Fintype.card J * θ < 1)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {E : Set (D → Fin n → ℝ)} (he : MeasurableSet E) :
    Measurable (fun p : MatchingPoint J R S D N ↦ (restrictedMatchingLaw f θ x p).real E) := by
  simp only [restrictedMatchingLaw_real f hθ hs hx _ he]
  exact matchingLaw_measurable hθ hs hx (measurable_selectRows _ he)

variable [DecidableEq J] [Nonempty D] [Fintype R] [LinearOrder R]
  [Nonempty (Pairing R (Fin N))] {p₀ p₁ : PMF S}

theorem restrictedMatchingPrior_event (hm : MatchedMoments L x p₀.toMeasure p₁.toMeasure)
    (hL : 1 ≤ L) (hn : 1 < N) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hb' : b ≤ 1 - Fintype.card J * θ) (ht : |θ / b| ≤ 1)
    (hs : |θ / b| * Real.sqrt (8 * Fintype.card D) ≤ 1 / 2)
    {E : Set (D → Fin n → ℝ)} (he : MeasurableSet E) :
    |(∫ q, (restrictedMatchingLaw f θ x q).real E ∂matchingPrior J R D N p₁) -
      ∫ q, (restrictedMatchingLaw f θ x q).real E ∂matchingPrior J R D N p₀| ≤
        matchingDistance N (Fintype.card D) (Fintype.card J) L (θ / b) := by
  have h : Fintype.card J * θ < 1 := by linarith
  simp only [restrictedMatchingLaw_real f hθ h hm.range _ he]
  exact matchingPrior_event hm hL hn hθ hb hb' ht hs (measurable_selectRows _ he)

end TMO
