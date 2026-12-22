/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Margins.MarginalCorner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating two marginal changes from the cross-block interaction
-/

@[expose] public section
open MeasureTheory Matrix Real
open ELU
namespace TMO

theorem marginal_three_errors {x y z a b c d P Q : ℝ}
    (hx : |x - (a + b)| ≤ P) (hy : |y - c| ≤ P) (hz : |z - d| ≤ P)
    (ha : |a - c| ≤ Q) (hb : |b - d| ≤ Q) :
    |x - y - z| ≤ 3 * P + 2 * Q := by
  obtain ⟨hx1,hx2⟩ := abs_le.mp hx
  obtain ⟨hy1,hy2⟩ := abs_le.mp hy
  obtain ⟨hz1,hz2⟩ := abs_le.mp hz
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
  {A B A' B' R S T : Matrix I I ℝ} {E F : Set (D → I → ℝ)} {a r t e b : ℝ}

/-- Only three corners contribute. The unchanged corner has zero marginal error. -/
noncomputable def marginalRectangle (A B A' B' R S T : Matrix I I ℝ)
    (E F : Set (D → I → ℝ)) :=
  (pairedEventCov A' B' R E F - pairedEventCov A B R E F) -
    (pairedEventCov A' B S E F - pairedEventCov A B S E F) -
    (pairedEventCov A B' T E F - pairedEventCov A B T E F)

theorem marginalRectangle_bound (h : MarginalCorner A B R a r t)
    (g : MarginalCorner A B S a r t) (k : MarginalCorner A B T a r t)
    (ha : 0 < a) (hr : 0 ≤ r) (ht : 1 < t)
    (hb : 0 ≤ b) (hs : EuclideanBound (R - S) b) (hv : EuclideanBound (R - T) b)
    (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : ∀ x, -x ∈ E ↔ x ∈ E) (hf : ∀ y, -y ∈ F ↔ y ∈ F)
    (hh : A'.IsHermitian) (hk : B'.IsHermitian) (hz : 0 ≤ e)
    (hi : ∀ i j, |A' i j - A i j| ≤ e) (hj : ∀ i j, |B' i j - B i j| ≤ e)
    (hu : Fintype.card I * (e / a) ≤ 3 / 4) :
    let u := noiseSize (Fintype.card D) (Fintype.card I) (e / a) 1
    |marginalRectangle A B A' B' R S T E F| ≤
      3 * (marginalRemainderConstant a * r ^ 2 * u ^ 2) +
      2 * (2 * crossConstant a t * r * b * u) := by
  have h0 (x : ℝ) : |x - x| ≤ e := by simpa using hz
  have h1 := h.expansion ha hr hm hn he hf hh hk hz hi hj hu
  have h2 := g.expansion ha hr hm hn he hf hh h.lower.right.hermitian hz hi
    (fun _ _ ↦ h0 _) hu
  have h3 := k.expansion ha hr hm hn he hf h.lower.left.hermitian hk hz
    (fun _ _ ↦ h0 _) hj hu
  have hz' (M : Matrix I I ℝ) : noiseDirection a M M = 0 := by simp [noiseDirection]
  simp only [hz', rightMarginalScore_zero_direction, add_zero] at h2
  simp only [hz', leftMarginalScore_zero_direction, zero_add] at h3
  have hl := TMO.CrossDomain.left_score_change h.split g.split
    ha ht hr h.bound g.bound hb hs hm hn hf
    (noiseDirection_hermitian h.lower.left.hermitian hh a) (div_nonneg hz ha.le)
    (noiseDirection_entries ha hi)
  have ht' := TMO.CrossDomain.right_score_change h.split k.split
    ha ht hr h.bound k.bound hb hv hm hn he
    (noiseDirection_hermitian h.lower.right.hermitian hk a) (div_nonneg hz ha.le)
    (noiseDirection_entries ha hj)
  exact marginal_three_errors h1 h2 h3 hl ht'

end TMO
