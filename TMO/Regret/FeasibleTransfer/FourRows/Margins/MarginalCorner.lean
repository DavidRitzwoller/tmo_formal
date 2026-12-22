/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Margins.MarginalCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single corner of the four-point covariance difference
-/

@[expose] public section
open MeasureTheory Matrix Real
open ELU
namespace TMO

variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
  {A B A' B' R : Matrix I I ℝ} {E F : Set (D → I → ℝ)} {a r t e b : ℝ}

/-- Admissibility at the two fixed margins, before and after splitting the noise. -/
structure MarginalCorner (A B R : Matrix I I ℝ) (a r t : ℝ) : Prop where
  lower : SpectralLower (pairedCov A B R) (2 * a)
  split : CrossDomain (A - a • (1 : Matrix I I ℝ)) (B - a • (1 : Matrix I I ℝ)) R a t
  bound : EuclideanBound R r

theorem SpectralLower.corner (h : SpectralLower (pairedCov A B R) (2 * a))
    (ht : 1 ≤ t) (hb : 0 ≤ b) (hr : ∀ i j, |R i j| ≤ b)
    (hc : Fintype.card (I ⊕ I) * ((t - 1) * b) < a) (hd : EuclideanBound R r) :
    MarginalCorner A B R a r t := by
  have hs := h.split_margins a
  rw [show 2 * a - a = a by ring] at hs
  exact ⟨h, hs.crossDomain ht hb hr hc, hd⟩

theorem MarginalCorner.expansion (h : MarginalCorner A B R a r t)
    (ha : 0 < a) (hr : 0 ≤ r) (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : ∀ x, -x ∈ E ↔ x ∈ E) (hf : ∀ y, -y ∈ F ↔ y ∈ F)
    (hh : A'.IsHermitian) (hk : B'.IsHermitian) (hz : 0 ≤ e)
    (hi : ∀ i j, |A' i j - A i j| ≤ e) (hj : ∀ i j, |B' i j - B i j| ≤ e)
    (ht : Fintype.card I * (e / a) ≤ 3 / 4) :
    let U := A - a • (1 : Matrix I I ℝ)
    let V := B - a • (1 : Matrix I I ℝ)
    let x := leftMarginalScore U V R a E F (noiseDirection a A A')
    let y := rightMarginalScore U V R a E F (noiseDirection a B B')
    let u := noiseSize (Fintype.card D) (Fintype.card I) (e / a) 1
    |pairedEventCov A' B' R E F - pairedEventCov A B R E F - (x + y)| ≤
      marginalRemainderConstant a * r ^ 2 * u ^ 2 := by
  have hp (M : Matrix I I ℝ) (G : Set (D → I → ℝ)) :
      (centeredArrayLaw D M).real G ≤ 1 := by
    have := centeredArrayLaw_probability D M
    exact measureReal_le_one
  have H := (h.lower.marginal_endpoints ha (by linarith) hr h.bound hm hn he hf hh hk hz hi hj
    ht (le_refl 1) (exp_le_one_iff.mpr (by norm_num)) (hp _ _) (hp _ _) (hp _ _) (hp _ _)).2
  rw [show 2 * a - a = a by ring, mul_one] at H
  exact H

end TMO
