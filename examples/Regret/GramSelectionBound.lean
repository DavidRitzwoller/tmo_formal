import TMO.Regret.FeasibleTransfer.RepeatedIndices.GramSelectionBound
import ELU.Probability.Conditional.EventDifference
import Mathlib.Tactic.Linarith

open TMO
open MeasureTheory ProbabilityTheory Matrix Real ELU

-- The diagonal error controls covariance with any other pair of
-- indicators even if the other selection uses the very same draw.
example {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {μ : Measure Ω} {A P : Matrix I I ℝ} {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    {C r δ : ℝ} {i : I} {X : Ω → Fin d → I → ℝ} (h : GaussianArray μ X A B)
    (hb : B.IsHermitian) (hc : 0 < C) (hu : ∀ j, hb.eigenvalues j ≤ C)
    (hi : A i i = 1) (hp : RemovalBound A P i i r)
    (ht : 0 ≤ ∑ j, B j j) (he : exp (-((∑ j, B j j) / (16 * C))) ≤ r ^ 2)
    (hd : δ ≤ (∑ j, B j j) / 4)
    (h₁ : MeasurableSet {ω | δ ≤ |rowGram (mixRows P (X ω)) i i|})
    (h₂ : MeasurableSet {ω | δ ≤ |rowGram (X ω) i i|})
    {s t : Set Ω} (hs : MeasurableSet s) (ht' : MeasurableSet t) :
    |eventDifferenceCov μ {ω | δ ≤ |rowGram (mixRows P (X ω)) i i|}
      {ω | δ ≤ |rowGram (X ω) i i|} s t| ≤ 144 * r ^ 2 := by
  have := h.joint.isProbabilityMeasure
  exact (eventDifferenceCov_le μ h₁ h₂ hs ht').trans
    (by linarith [TMO.GaussianArray.gram_selection_quadratic h hb hc hu hi hp ht he hd])
