/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.MatchingExperiment.Priors.MatchingMask
public import ELU.Statistics.Decision.LabelPrior

/-!
# Product priors for matching covariances and unrestricted means

The observed law at a parameter has fixed means. The prior only
enters when averaging its event probabilities.
-/

@[expose] public section
open MeasureTheory Real Finset
open scoped BigOperators
open ELU
namespace TMO

abbrev MatchingPoint (J R S D : Type*) (n : ℕ) :=
  LabelPoint J S (Pairing R (Fin n)) (D → ℝ)

variable {J R S D : Type*} {n : ℕ} [Fintype J] [Fintype D]
  {x : S → ℝ} {θ : ℝ}

noncomputable def matchingLaw (θ : ℝ) (x : S → ℝ) (p : MatchingPoint J R S D n) :=
  shiftedArrayLaw (matchingCov θ (x ∘ p.1.1) p.1.2) p.2

theorem matchingCov_psd (hθ : 0 ≤ θ) (hs : Fintype.card J * θ < 1)
    {w : J → ℝ} (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1) (v : J → Pairing R (Fin n)) :
    (matchingCov θ w v).PosSemidef :=
  ((matchingCov_lower w θ v hθ hw).posDef (sub_pos.mpr hs)).posSemidef

theorem matchingLaw_probability (hθ : 0 ≤ θ) (hs : Fintype.card J * θ < 1)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (p : MatchingPoint J R S D n) :
    IsProbabilityMeasure (matchingLaw θ x p) := by
  have hh : ProbabilityTheory.IsGaussian (matchingLaw θ x p) :=
    shiftedArrayLaw_gaussian (matchingCov_psd hθ hs (fun i ↦ hx (p.1.1 i)) p.1.2) p.2
  infer_instance

variable [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
  [MeasurableSpace (Pairing R (Fin n))] [MeasurableSingletonClass (Pairing R (Fin n))]

theorem matchingLaw_measurable [Finite R] (hθ : 0 ≤ θ) (hs : Fintype.card J * θ < 1)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {E : Set (D → Fin n → ℝ)} (he : MeasurableSet E) :
    Measurable (fun p : MatchingPoint J R S D n ↦ (matchingLaw θ x p).real E) := by
  classical
  let := Fintype.ofFinite R
  let B (q : (J → S) × (J → Pairing R (Fin n))) := matchingCov θ (x ∘ q.1) q.2
  have hb (i k : Fin n) : Measurable (fun p : MatchingPoint J R S D n ↦ B p.1 i k) :=
    (measurable_of_finite (fun q ↦ B q i k)).comp measurable_fst
  exact measurable_shiftedArrayLaw hb
    (fun p ↦ matchingCov_psd hθ hs (fun i ↦ hx (p.1.1 i)) p.1.2) measurable_snd he

variable [DecidableEq J] [Fintype R] [LinearOrder R] [Nonempty (Pairing R (Fin n))]

noncomputable def matchingPrior (J R D : Type*) [Fintype J] [DecidableEq J] [Fintype R]
    [LinearOrder R] [Fintype D] (n : ℕ) [Nonempty (Pairing R (Fin n))]
    [MeasurableSpace (Pairing R (Fin n))] (p : PMF S) : Measure (MatchingPoint J R S D n) :=
  labelPrior J (Pairing R (Fin n)) p.toMeasure (meanPrior D n (Fintype.card D ^ 2))

omit [Finite S] [MeasurableSingletonClass S] [MeasurableSingletonClass (Pairing R (Fin n))] in
theorem matchingPrior_probability (p : PMF S) :
    IsProbabilityMeasure (matchingPrior J R D n p) := by
  have := meanPrior_probability D n ((Fintype.card D : ℝ) ^ 2)
  exact labelPrior_probability _ _ _ _

noncomputable def matchingReference (θ : ℝ) (x : S → ℝ) (E : Set (D → Fin n → ℝ))
    (u : J → S) (v : J → Pairing R (Fin n)) : ℝ :=
  (centeredArrayLaw D (((Fintype.card D : ℝ) ^ 2 - 1) • meanProjection n +
    layerCov residualMatch θ (x ∘ u) v)).real E

theorem matchingPrior_reference [Nonempty D] (hθ : 0 ≤ θ) (hs : Fintype.card J * θ < 1)
    (hn : 0 < n) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (p : PMF S)
    {E : Set (D → Fin n → ℝ)} (he : MeasurableSet E) :
    |(∫ q, (matchingLaw θ x q).real E ∂matchingPrior J R D n p) -
      ∫ u, 𝔼 v : J → Pairing R (Fin n), matchingReference θ x E u v
        ∂Measure.pi (fun _ ↦ p.toMeasure)| ≤ √(1 / (Fintype.card D : ℝ) ^ 3) := by
  have := meanPrior_probability D n ((Fintype.card D : ℝ) ^ 2)
  refine labelPrior_compare _ _ (matchingLaw_measurable hθ hs hx he) (fun q ↦ ?_) ?_
  · have := matchingLaw_probability hθ hs hx q
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  · intro u v
    exact matching_mask_event v (fun j ↦ hx (u j)) hn hθ hs he

end TMO
