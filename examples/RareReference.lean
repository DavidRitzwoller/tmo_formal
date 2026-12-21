import TMO.Bias.RarePairs.GaussianGramReference
import ELU.Probability.Gaussian.GramMatrices.Comparison.GoodEventComparison
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open TMO
open MeasureTheory ELU Set

-- Correlation may fluctuate. Only its second moment and the
-- mean two-sided tail are controlled.
open Real

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (w : Fin d → ℝ) (δ : ℝ) {r L P : ℝ} {c : Ω → ℝ}
    (hi : Integrable (fun ω ↦ gaussianGramTail w δ 1 (c ω)) μ)
    (hp : (∫ ω, gaussianGramTail w δ 1 (c ω) ∂μ) ≤ P)
    (hr : Integrable (fun ω ↦ |c ω| ^ 2) μ) (hs : 0 < r)
    (hR : (∫ ω, |c ω| ^ 2 ∂μ) ≤ r ^ 2) (hL : 1 ≤ L) (hP : exp (-L) ≤ P)
    (hd : 2 * r ≤ 1 / 2) (ht : 16 * (2 * r) * quadraticLevel d L ≤ 1) :
    gaussianGramTail w δ 1 0 ≤ 3 * P * exp 1 := by
  refine (le_add_of_nonneg_right (exp_pos (-L)).le).trans ?_
  exact gaussianGramTail_reference w δ (a := fun _ ↦ 1) (c := c) (R := fun ω ↦ |c ω|)
    (by simpa only [div_one] using hi) (by simpa only [div_one] using hp)
    hr hs hR hL hP hd ht (fun ω h ↦ by simpa using h)
