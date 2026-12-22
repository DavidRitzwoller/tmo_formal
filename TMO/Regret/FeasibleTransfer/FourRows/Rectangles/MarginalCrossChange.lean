/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Margins.MarginalRectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint changes of the marginal and cross covariances
-/

@[expose] public section
open MeasureTheory Matrix Real
open ELU
namespace TMO

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq I]
  {A B R S : Matrix I I ℝ} {E F : Set (D → I → ℝ)} {a r t e m : ℝ}

/-- Change both smoothed events, then difference over the two cross blocks. -/
theorem CrossDomain.smoothed_change (h : CrossDomain A B R a t)
    (g : CrossDomain A B S a t) (ha : 0 < a) (ht : 1 < t)
    (hr : 0 ≤ r) (hs : EuclideanBound R r) (hv : EuclideanBound S r)
    (hz : 0 ≤ e) (hd : EuclideanBound (R - S) e)
    (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : ∀ x, -x ∈ E ↔ x ∈ E) (hf : ∀ y, -y ∈ F ↔ y ∈ F)
    {H K : Matrix I I ℝ} (hh : H.IsHermitian) (hk : K.IsHermitian) (hp : 0 ≤ m)
    (hi : ∀ i j, |H i j| ≤ m) (hj : ∀ i j, |K i j| ≤ m)
    (hu : Fintype.card I * m ≤ 3 / 4) :
    let f := fun X ↦ pairedEventCov (A + a • (1 + H)) (B + a • (1 + K)) X E F -
      pairedEventCov (A + a • (1 : Matrix I I ℝ)) (B + a • (1 : Matrix I I ℝ)) X E F
    |f R - f S| ≤ 16 * exp 1 * crossConstant a t * r * e *
      noiseSize (Fintype.card D) (Fintype.card I) m 1 := by
  have p (M : Matrix I I ℝ) (G : Set (D → I → ℝ)) :
      (centeredArrayLaw D M).real G ≤ 1 := by
    have := centeredArrayLaw_probability D M
    exact measureReal_le_one
  have hl := noiseVariation hm (h.lower.left.posDef ha).posSemidef ha.le hh hp hi hu
    (le_refl 1) (exp_le_one_iff.mpr (by norm_num)) (p _ _) (p _ _)
  have hv' := noiseVariation hn (h.lower.right.posDef ha).posSemidef ha.le hk hp hj hu
    (le_refl 1) (exp_le_one_iff.mpr (by norm_num)) (p _ _) (p _ _)
  have hH := ((spectralLower_identity_add hh hp hi).posDef (by linarith)).posSemidef
  have hK := ((spectralLower_identity_add hk hp hj).posDef (by linarith)).posSemidef
  have h0 : ((1 : Matrix I I ℝ) + 0).PosSemidef := by rw [add_zero]; exact .one
  have base (X : Matrix I I ℝ) (hX : (pairedCov A B X).PosSemidef) :=
    pairedEventCov_smoothed hX h0 h0 ha.le hm hn
  simp only [add_zero] at base
  have hR := (h.lower.posDef ha).posSemidef
  have hS := (g.lower.posDef ha).posSemidef
  have hx := TMO.CrossDomain.functional_change h g ha ht hr hs hv hz hd hl.change hv'.final
    (.inr (smoothedEvent_even hn hf hK a))
  have hy := TMO.CrossDomain.functional_change h g ha ht hr hs hv hz hd hl.initial hv'.change
    (.inl (smoothedEvent_even hm he h0 a))
  simp only [sqrt_one, mul_one] at hx hy
  dsimp only
  rw [pairedEventCov_smoothed hR hH hK ha.le hm hn, base R hR,
    pairedEventCov_smoothed hS hH hK ha.le hm hn, base S hS,
    pairedFunctional_difference hR hl hv', pairedFunctional_difference hS hl hv',
    add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))

theorem MarginalCorner.cross_change (h : MarginalCorner A B R a r t)
    (g : MarginalCorner A B S a r t) (ha : 0 < a) (ht : 1 < t)
    (hr : 0 ≤ r) (hz : 0 ≤ e) (hd : EuclideanBound (R - S) e)
    (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : ∀ x, -x ∈ E ↔ x ∈ E) (hf : ∀ y, -y ∈ F ↔ y ∈ F)
    {A' B' : Matrix I I ℝ} (hh : A'.IsHermitian) (hk : B'.IsHermitian) (hp : 0 ≤ m)
    (hi : ∀ i j, |A' i j - A i j| ≤ m) (hj : ∀ i j, |B' i j - B i j| ≤ m)
    (hu : Fintype.card I * (m / a) ≤ 3 / 4) :
    |(pairedEventCov A' B' R E F - pairedEventCov A B R E F) -
      (pairedEventCov A' B' S E F - pairedEventCov A B S E F)| ≤
      16 * exp 1 * crossConstant a t * r * e *
        noiseSize (Fintype.card D) (Fintype.card I) (m / a) 1 := by
  have h' := TMO.CrossDomain.smoothed_change h.split g.split
    ha ht hr h.bound g.bound hz hd hm hn he hf
    (noiseDirection_hermitian h.lower.left.hermitian hh a)
    (noiseDirection_hermitian h.lower.right.hermitian hk a) (div_nonneg hp ha.le)
    (noiseDirection_entries ha hi) (noiseDirection_entries ha hj) hu
  dsimp only at h'
  rw [noiseDirection_restore ha, noiseDirection_restore ha,
    sub_add_cancel, sub_add_cancel] at h'
  exact h'

end TMO
