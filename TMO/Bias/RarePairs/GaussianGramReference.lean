/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Comparison.GoodEventComparison
public import ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramDifference
import Mathlib.Tactic.Linarith

/-!
# A reference probability from random Gaussian product parameters
-/

@[expose] public section
open MeasureTheory Real
open ELU
namespace TMO

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℕ} {L r P D : ℝ} {a c R : Ω → ℝ}

/-- Transfer a bound for the mean of a random tail probability to the
unit-scale independent law. The random parameters only need to be close
on the good event, and may depend on one another. -/
theorem gaussianGramTail_reference (w : Fin d → ℝ) (δ : ℝ)
    (hi : Integrable (fun ω ↦ gaussianGramTail w δ (a ω) (c ω / a ω)) μ)
    (hp : (∫ ω, gaussianGramTail w δ (a ω) (c ω / a ω) ∂μ) ≤ P)
    (hr : Integrable (fun ω ↦ R ω ^ 2) μ) (hs : 0 < r)
    (hR : (∫ ω, R ω ^ 2 ∂μ) ≤ r ^ 2) (hL : 1 ≤ L) (hP : exp (-L) ≤ P)
    (hd : D ≤ 1 / 2) (ht : 16 * D * quadraticLevel d L ≤ 1)
    (hc : ∀ ω, R ω ≤ 2 * r → |a ω - 1| + |c ω| ≤ D) :
    gaussianGramTail w δ 1 0 + exp (-L) ≤ 3 * P * exp 1 := by
  refine good_event_comparison hi hr (fun _ ↦ (gaussianGramTail_range _ _ _ _).1)
    (add_nonneg (gaussianGramTail_range _ _ _ _).1 (exp_pos _).le)
    (exp_pos _).le (exp_pos _).le hp hP hs hR ?_
  intro ω hω
  exact (gaussianGramTail_transport w δ (hc ω hω) hd hL).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht)
      (add_nonneg (gaussianGramTail_range _ _ _ _).1 (exp_pos _).le))

end TMO
