/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Signs.SignedBlocks

/-!
# The signed comparison in the original Gaussian coordinates
-/

@[expose] public section
open MeasureTheory Matrix Finset
open ELU
namespace TMO

variable {I J D H K : Type*} [Fintype I] [Fintype J] [Fintype D] [Fintype H] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {A : Matrix I I ℝ} {B : Matrix J J ℝ} {U V : K → Matrix I J ℝ}
  {S T : H → Matrix I J ℝ} {σ : H → K → ℝ}
  {b : K → ℝ} {c t e p : ℝ} {E : Set (D → I → ℝ)} {F : Set (D → J → ℝ)}

theorem SignedBlocks.covariances (h : SignedBlocks A B t σ S U b)
    (g : SignedBlocks A B t σ T V b) (hs : OrthogonalSigns σ)
    (ha : SpectralLower A c) (hb : SpectralLower B c) (hc : 0 < c) (ht : 1 < t)
    (hu : ∀ k, 0 ≤ b k) (he : 0 ≤ e) (hd : ∀ i, EuclideanBound (S i - T i) e)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : ∀ x, -x ∈ F ↔ x ∈ F)
    (hx : (centeredArrayLaw D A).real E ≤ p) (hy : (centeredArrayLaw D B).real F ≤ p) :
    |∑ i, (pairedEventCov A B (S i) E F - pairedEventCov A B (T i) E F -
      ∑ k, (pairedEventCov A B (U k) E F - pairedEventCov A B (V k) E F))| ≤
      signedChangeCost H t⁻¹ (e / c) (fun k ↦ b k / c)
        (fun k ↦ ((∑ l, b l) - b k) / c) * p := by
  classical
  obtain ⟨P⟩ := ha.whitening hc
  obtain ⟨Q⟩ := hb.whitening hc
  have hx' := ((P.restoreLaw D (ha.posDef hc).posSemidef).measureReal_preimage
    hm.nullMeasurableSet).trans_le hx
  have hy' := ((Q.restoreLaw D (hb.posDef hc).posSemidef).measureReal_preimage
    hn.nullMeasurableSet).trans_le hy
  have hh := h.standardize D g hs P Q hc ht hu he hd
  simp_rw [fun i ↦ pairedEventCov_transfer P Q (h.total i).base hm hn,
    fun i ↦ pairedEventCov_transfer P Q (g.total i).base hm hn,
    fun k ↦ pairedEventCov_transfer P Q (h.part k).base hm hn,
    fun k ↦ pairedEventCov_transfer P Q (g.part k).base hm hn]
  exact hh.events _ _ _ _ _ _ (fun x ↦ by simp only [Set.mem_preimage, restoreRows_neg, hf]) hx' hy'

end TMO
