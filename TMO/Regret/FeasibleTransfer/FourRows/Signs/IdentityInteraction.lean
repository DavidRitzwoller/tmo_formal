/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Signs.EntrySigns
public import TMO.Regret.FeasibleTransfer.FourRows.Signs.SignedBlockEvents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite changes of a two by two cross interaction at identity margins
-/

@[expose] public section
open MeasureTheory Matrix Real Finset
open ELU
namespace TMO

variable {D : Type*} [Fintype D] {R T W : Matrix (Fin 2) (Fin 2) ℝ}
  {E F : Set (D → Fin 2 → ℝ)} {e t p : ℝ}

theorem pairedEventCov_signedTwo (h : CrossRay 1 1 R t)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (he : RowSignInvariant E)
    (hf : RowSignInvariant F) (i : Fin 2 × Fin 2) :
    pairedEventCov 1 1 (signedTwo R i) E F = pairedEventCov 1 1 R E F :=
  pairedEventCov_sign h.base hm hn he hf (twoSign_sq _) (twoSign_sq _)

/-- After subtracting the single-entry changes, one factor is the
entry displacement and two further factors have distinct positions. -/
theorem identityInteraction_change (h : CrossRay 1 1 R t) (g : CrossRay 1 1 T t) (ht : 1 < t)
    (hu : ∀ i j, |R i j| ≤ |W i j|) (hv : ∀ i j, |T i j| ≤ |W i j|)
    (hz : 0 ≤ e) (hd : ∀ i j, |R i j - T i j| ≤ e)
    (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : RowSignInvariant E) (hf : RowSignInvariant F)
    (hx : (centeredArrayLaw D (1 : Matrix (Fin 2) (Fin 2) ℝ)).real E ≤ p)
    (hy : (centeredArrayLaw D (1 : Matrix (Fin 2) (Fin 2) ℝ)).real F ≤ p) :
    |pairedEventCov 1 1 R E F - pairedEventCov 1 1 T E F -
      ∑ k, (pairedEventCov 1 1 (crossPiece R k) E F - pairedEventCov 1 1 (crossPiece T k) E F)| ≤
        insertionConstant t⁻¹ * (4 * e) * crossInteraction W * p := by
  let b := fun k : Fin 2 × Fin 2 ↦ |W k.1 k.2|
  have h0 := spectralLower_identity (Fin 2)
  have hn' (x) : -x ∈ F ↔ x ∈ F := by
    change (fun j i ↦ -x j i) ∈ F ↔ x ∈ F
    simpa using hf (fun _ ↦ -1) (by intro; norm_num) x
  have hs := (h.signedBlocks (b := b) (fun k ↦ hu k.1 k.2)).covariances
    (g.signedBlocks (fun k ↦ hv k.1 k.2)) entrySign_orthogonal h0 h0 one_pos ht
    (fun _ ↦ abs_nonneg _) (by positivity : 0 ≤ 4 * e) (signedTwo_difference hd) hm hn hn' hx hy
  simp only [pairedEventCov_signedTwo h hm hn he hf, pairedEventCov_signedTwo g hm hn he hf,
    sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), signedChangeCost,
    div_one, b] at hs
  unfold crossInteraction crossSize
  linarith only [hs]

end TMO
