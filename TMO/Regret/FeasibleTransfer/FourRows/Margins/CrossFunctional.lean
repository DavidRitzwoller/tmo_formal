/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.FunctionalTransfer
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedFunctional
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.CrossEstimates
import Mathlib.Tactic.Ring

/-!
# Comparing Gaussian functionals when the cross block changes
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Matrix
open ELU
namespace TMO

variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℝ} {B : Matrix J J ℝ} {S T : Matrix I J ℝ}
  {f : (D → I → ℝ) → ℝ} {g : (D → J → ℝ) → ℝ} {a b r t c e : ℝ}

theorem CrossDomain.functional_change (h : CrossDomain A B S c t) (h' : CrossDomain A B T c t)
    (hc : 0 < c) (ht : 1 < t) (hr : 0 ≤ r) (hs : EuclideanBound S r) (hs' : EuclideanBound T r)
    (he : 0 ≤ e) (hd : EuclideanBound (S - T) e)
    (hf : SecondBound (centeredArrayLaw D A) f a)
    (hg : SecondBound (centeredArrayLaw D B) g b)
    (heven : (∀ x, f (-x) = f x) ∨ (∀ y, g (-y) = g y)) :
    |pairedFunctional A B S f g - pairedFunctional A B T f g| ≤
      2 * crossConstant c t * r * e * a * b := by
  classical
  obtain ⟨P⟩ := h.lower.left.whitening hc
  obtain ⟨Q⟩ := h.lower.right.whitening hc
  have hl := hf.pullback (P.restoreLaw D (h.lower.left.posDef hc).posSemidef)
  have hm := hg.pullback (Q.restoreLaw D (h.lower.right.posDef hc).posSemidef)
  have hx := gaussianArray_id D (h.lower.posDef hc).posSemidef
  have hy := gaussianArray_id D (h'.lower.posDef hc).posSemidef
  have hp := hx.pairedCoupling measurable_id h.lower.left.hermitian h.lower.right.hermitian P Q
  have hq := hy.pairedCoupling measurable_id h.lower.left.hermitian h.lower.right.hermitian P Q
  have ht0 := zero_lt_one.trans ht
  have hh := hp.functional_change hq hl hm
    (heven.imp (fun u x ↦ by rw [restoreRows_neg, u]) (fun u y ↦ by rw [restoreRows_neg, u]))
    (inv_pos.mpr ht0).le (inv_lt_one_of_one_lt₀ ht)
    (standardCross_strict D P Q ht0 h.enlarged) (standardCross_strict D P Q ht0 h'.enlarged)
    (div_nonneg hr hc.le) (standardCross_bound D P Q hc hs) (standardCross_bound D P Q hc hs')
    (div_nonneg he hc.le) (by rw [← standardCross_sub]; exact standardCross_bound D P Q hc hd)
  simp only [id_eq, restoreRows_rowVector P.inverse, restoreRows_rowVector Q.inverse] at hh
  refine hh.trans_eq ?_
  unfold crossConstant
  ring

end TMO
