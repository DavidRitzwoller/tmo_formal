/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Chaos.WickSeries
public import TMO.Minimax.MatchingExperiment.Coefficients.MatchingChaos
public import ELU.Analysis.Series.MixedLaplaceSeries

/-!
# Signed test bounds for a matching mixture

The transformed covariance perturbation is a matching form evaluated
at a centered contraction of the test vector. Two mixing distributions
can differ in the first moment while agreeing from order two through L.
-/

@[expose] public section
open MeasureTheory Real Finset Matrix
open scoped BigOperators
open ELU
namespace TMO

variable {K I D R S : Type*} [Fintype K] [Fintype I] [Fintype D] [Fintype R]
  [DecidableEq I] [DecidableEq D] [LinearOrder R]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]

/-- The matching transform is an identity of integrals under the actual law. -/
def MatchingLaplace (R : Type*) [Fintype R] [LinearOrder R] (C : Matrix (D × I) K ℝ)
    (x : S → ℝ) (p : PMF S) (t : ℝ) (Q : Measure (K → ℝ)) : Prop :=
  ∀ z, (∫ y, wickExp z y ∂Q) =
    𝔼 e : Pairing R I, ∫ i, exp (t * x i * matchForm e (C *ᵥ z)) ∂p.toMeasure

variable {C : Matrix (D × I) K ℝ} {x : S → ℝ} {t : ℝ} {p p₀ p₁ : PMF S}
  {Q Q₀ Q₁ : Measure (K → ℝ)} {L : ℕ} [Nonempty (Pairing R I)]

omit [DecidableEq D] in
theorem MatchingLaplace.memLp (hq : MatchingLaplace R C x p t Q) (z : K → ℝ) :
    MemLp (wickExp z) 2 Q := by
  let := Fintype.ofFinite S
  refine wick_memLp_of_transform (fun u ↦ ?_) z
  rw [hq u]
  apply ne_of_gt
  refine expect_pos (fun e _ ↦ ?_) univ_nonempty
  rw [PMF.integral_eq_sum]
  simp only [smul_eq_mul]
  obtain ⟨i, hi⟩ := p.support_nonempty
  exact sum_pos' (fun _ _ ↦ by positivity)
    ⟨i, mem_univ _, mul_pos (ENNReal.toReal_pos hi (p.apply_ne_top _)) (exp_pos _)⟩

noncomputable def matchingSeries (R : Type*) [Fintype R] [LinearOrder R]
    (C : Matrix (D × I) K ℝ) (x : S → ℝ) (p₀ p₁ : PMF S) (t : ℝ) (j : ℕ) :
    WhiteL2 K →ₗ[ℝ] ℝ :=
  (t ^ j * signedMoment x p₀.toMeasure p₁.toMeasure j) • matchingChaos C R j

theorem MatchingLaplace.signed_series (h₀ : MatchingLaplace R C x p₀ t Q₀)
    (h₁ : MatchingLaplace R C x p₁ t Q₁) (hz : ∀ z d, ∑ i, (C *ᵥ z) (d, i) = 0)
    (z : K → ℝ) :
    HasSum (fun j ↦ matchingSeries R C x p₀ p₁ t j (wickVector z))
      ((∫ y, wickExp z y ∂Q₁) - ∫ y, wickExp z y ∂Q₀) := by
  simp only [matchingSeries, LinearMap.smul_apply, smul_eq_mul,
    matchingChaos_wick C R hz, h₁ z, h₀ z]
  exact signed_exp_series p₀ p₁ x (fun e ↦ matchForm e (C *ᵥ z)) t

omit [MeasurableSingletonClass S] [Finite S] in
theorem matchingSeries_bound (R : Type*) [Fintype R] [LinearOrder R] [Nonempty (Pairing R I)]
    (hm : MatchedMoments L x p₀.toMeasure p₁.toMeasure) (hL : 1 ≤ L)
    (hc : EuclideanBound C 1) (hn : 1 < Fintype.card I)
    (ht : |t| * √(8 * Fintype.card D) ≤ 1 / 2)
    (f : WhiteL2 K) (a : ℝ) (ha : HasSum (fun j ↦ matchingSeries R C x p₀ p₁ t j f) a) :
    |a| ≤ (|t| / L ^ 2 *
      (√((Fintype.card D : ℝ) * Fintype.card I) / (Fintype.card I - 1)) +
      (1 / 2 : ℝ) ^ L) * ‖f‖ := by
  exact hm.series_bound hL (c := fun j ↦ matchingChaos C R j f) ht (by positivity)
    (norm_nonneg f) (matchingChaos_first C R hc hn f)
    (fun _ hj ↦ matchingChaos_bound C R hc hj f) ha

variable [IsFiniteMeasure Q₀] [IsFiniteMeasure Q₁]

omit [DecidableEq D] in
theorem MatchingLaplace.test (h₀ : MatchingLaplace R C x p₀ t Q₀)
    (h₁ : MatchingLaplace R C x p₁ t Q₁)
    (hm : MatchedMoments L x p₀.toMeasure p₁.toMeasure) (hL : 1 ≤ L)
    (hc : EuclideanBound C 1) (hz : ∀ z d, ∑ i, (C *ᵥ z) (d, i) = 0)
    (hn : 1 < Fintype.card I) (ht : |t| * √(8 * Fintype.card D) ≤ 1 / 2)
    {f : (K → ℝ) → ℝ} (hf : MemLp f 2 (whiteGaussian K))
    (hf₀ : MemLp f 2 Q₀) (hf₁ : MemLp f 2 Q₁) :
    |(∫ y, f y ∂Q₁) - ∫ y, f y ∂Q₀| ≤ (|t| / L ^ 2 *
      (√((Fintype.card D : ℝ) * Fintype.card I) / (Fintype.card I - 1)) +
      (1 / 2 : ℝ) ^ L) * ‖hf.toLp f‖ := by
  classical
  exact wick_series_bound h₀.memLp h₁.memLp _ (h₀.signed_series h₁ hz)
    (matchingSeries_bound R hm hL hc hn ht) hf hf₀ hf₁

omit [DecidableEq D] in
theorem MatchingLaplace.event (h₀ : MatchingLaplace R C x p₀ t Q₀)
    (h₁ : MatchingLaplace R C x p₁ t Q₁)
    (hm : MatchedMoments L x p₀.toMeasure p₁.toMeasure) (hL : 1 ≤ L)
    (hc : EuclideanBound C 1) (hz : ∀ z d, ∑ i, (C *ᵥ z) (d, i) = 0)
    (hn : 1 < Fintype.card I) (ht : |t| * √(8 * Fintype.card D) ≤ 1 / 2)
    {E : Set (K → ℝ)} (he : MeasurableSet E) :
    |Q₁.real E - Q₀.real E| ≤ |t| / L ^ 2 *
      (√((Fintype.card D : ℝ) * Fintype.card I) / (Fintype.card I - 1)) +
      (1 / 2 : ℝ) ^ L := by
  classical
  have hi : (1 : ℝ) < Fintype.card I := by exact_mod_cast hn
  exact wick_series_event h₀.memLp h₁.memLp _ (h₀.signed_series h₁ hz)
    (matchingSeries_bound R hm hL hc hn ht) (by positivity) he

end TMO
