/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.MatchingExperiment.Coefficients.MatchCoefficient
public import TMO.Minimax.MatchingExperiment.Coefficients.MatchingTrace
public import ELU.Probability.Gaussian.Chaos.ProjectedChaos

/-!
# A Gaussian expansion for the signed perfect matching experiment

On an exponential test, each even chaos extracts a moment of the
matching form. Only the quadratic chaos needs the sharper bound
that uses centering. The input map can be any contraction whose
output has mean zero in each copy.
-/

@[expose] public section
open Finset Real Matrix
open scoped BigOperators
open ELU
namespace TMO

variable {K D I : Type*} [Fintype K] [Fintype I] [Fintype D]

variable (C : Matrix (D × I) K ℝ)

variable [DecidableEq D] [DecidableEq I] (R : Type*) [Fintype R] [LinearOrder R]

noncomputable def matchingChaos (j : ℕ) : WhiteL2 K →ₗ[ℝ] ℝ :=
  if j = 1 then matchTrace.comp (projectedChaos C (1 + 1))
  else (matchCoeff R j).comp (projectedChaos C (j + j))

theorem matchingChaos_first (hc : EuclideanBound C 1) (hn : 1 < Fintype.card I) (f : WhiteL2 K) :
    |matchingChaos C R 1 f| ≤
      √((Fintype.card D : ℝ) * Fintype.card I) / (Fintype.card I - 1) * ‖f‖ := by
  have hi : (1 : ℝ) < Fintype.card I := by exact_mod_cast hn
  rw [matchingChaos, ite_eq_left (rfl : (1 : ℕ) = 1), LinearMap.comp_apply]
  exact (matchTrace_bound hn _).trans
    (mul_le_mul_of_nonneg_left (projectedChaos_norm_le C hc _ _) (by positivity))

variable [Nonempty (Pairing R I)]

theorem matchingChaos_wick (hz : ∀ t d, ∑ i, (C *ᵥ t) (d, i) = 0) (t : K → ℝ) (j : ℕ) :
    matchingChaos C R j (wickVector t) =
      (𝔼 e : Pairing R I, matchForm e (C *ᵥ t) ^ j) / j.factorial := by
  by_cases hj : j = 1
  · subst j
    rw [matchingChaos, ite_eq_left (rfl : (1 : ℕ) = 1), LinearMap.comp_apply, projectedChaos_wick,
      matchTrace_mean R _ (hz t)]
    simp only [pow_one]
  · rw [matchingChaos, ite_eq_right hj, LinearMap.comp_apply, projectedChaos_wick,
      matchCoeff_pure]

theorem matchingChaos_bound (hc : EuclideanBound C 1) {j : ℕ} (hj : j ≠ 1) (f : WhiteL2 K) :
    |matchingChaos C R j f| ≤ (√(8 * Fintype.card D)) ^ j * ‖f‖ := by
  rw [matchingChaos, ite_eq_right hj, LinearMap.comp_apply]
  exact (matchCoeff_bound R j _).trans
    (mul_le_mul_of_nonneg_left (projectedChaos_norm_le C hc _ _) (by positivity))

end TMO
