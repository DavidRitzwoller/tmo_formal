/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Margins.CrossFunctional
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.MarginalScore
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.MarginalEndpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marginal score differences with fixed Gaussian margins
-/

@[expose] public section
open MeasureTheory Matrix Real
open ELU
namespace TMO

variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
  {A B R T H K : Matrix I I ℝ} {E F : Set (D → I → ℝ)} {a r t e b : ℝ}

theorem leftMarginalScore_zero_direction (A B R : Matrix I I ℝ) (a : ℝ) (E F : Set (D → I → ℝ)) :
    leftMarginalScore A B R a E F 0 = 0 := by
  simpa only [zero_smul, zero_mul] using leftMarginalScore_smul A B R a E F 0 0

theorem rightMarginalScore_zero_direction (A B R : Matrix I I ℝ) (a : ℝ) (E F : Set (D → I → ℝ)) :
    rightMarginalScore A B R a E F 0 = 0 := by
  simpa only [zero_smul, zero_mul] using rightMarginalScore_smul A B R a E F 0 0

theorem CrossDomain.left_score_change (h : CrossDomain A B R a t) (g : CrossDomain A B T a t)
    (ha : 0 < a) (ht : 1 < t) (hr : 0 ≤ r) (hs : EuclideanBound R r) (hs' : EuclideanBound T r)
    (he : 0 ≤ e) (hd : EuclideanBound (R - T) e)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : ∀ y, -y ∈ F ↔ y ∈ F)
    (hh : H.IsHermitian) (hz : 0 ≤ b) (hi : ∀ i j, |H i j| ≤ b) :
    |leftMarginalScore A B R a E F H - leftMarginalScore A B T a E F H| ≤
      2 * crossConstant a t * r * e * noiseSize (Fintype.card D) (Fintype.card I) b 1 := by
  have h0 : ((1 : Matrix I I ℝ) + 0).PosSemidef := by rw [add_zero]; exact .one
  exact (TMO.CrossDomain.functional_change h g ha ht hr hs hs' he hd
    (smoothScore_unit hm a A hh hz hi)
    (smoothedEvent_unit hn a B 0) (.inr (smoothedEvent_even hn hf h0 a))).trans_eq (mul_one _)

theorem CrossDomain.right_score_change (h : CrossDomain A B R a t) (g : CrossDomain A B T a t)
    (ha : 0 < a) (ht : 1 < t) (hr : 0 ≤ r) (hs : EuclideanBound R r) (hs' : EuclideanBound T r)
    (he : 0 ≤ e) (hd : EuclideanBound (R - T) e)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : ∀ x, -x ∈ E ↔ x ∈ E)
    (hh : K.IsHermitian) (hz : 0 ≤ b) (hi : ∀ i j, |K i j| ≤ b) :
    |rightMarginalScore A B R a E F K - rightMarginalScore A B T a E F K| ≤
      2 * crossConstant a t * r * e * noiseSize (Fintype.card D) (Fintype.card I) b 1 := by
  have h0 : ((1 : Matrix I I ℝ) + 0).PosSemidef := by rw [add_zero]; exact .one
  exact (TMO.CrossDomain.functional_change h g ha ht hr hs hs' he hd (smoothedEvent_unit hm a A 0)
    (smoothScore_unit hn a B hh hz hi) (.inl (smoothedEvent_even hm hf h0 a))).trans_eq
    (by rw [mul_one])

end TMO
