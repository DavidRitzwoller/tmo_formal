/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.GramPairEnvelope
public import ELU.Algebra.Matrices.CovarianceEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-order expansion for the joint transform of two Gram entries
-/

@[expose] public section
open Matrix Real Finset
open ELU
namespace TMO

/-- The two products can have a common first coordinate. -/
structure GramReference (B : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  psd : B.PosSemidef
  diag : ∀ i, B i i = 1
  outer : B 1 3 = 0
  first : B 0 3 = 0
  second : B 1 2 = 0

variable {B S T : Matrix (Fin 4) (Fin 4) ℝ} {d : ℕ} {w : Fin d → ℝ} {r e c C : ℝ}

theorem GramReference.geometry (hb : GramReference B) (hr : r ≤ 1 / 16)
    (hs : InCovBall B r S) : (∀ i j, |S i j| ≤ 2) ∧ GramPairGeometry S := by
  have hu (i j : Fin 4) : |S i j| ≤ 2 := by
    have h := covariance_abs_le_diagonal_avg hb.psd i j
    rw [hb.diag, hb.diag] at h
    have he := (abs_sub_abs_le_abs_sub _ _).trans (hs.2 i j)
    linarith
  refine ⟨hu, hs.1.1, ?_, hu 0 2, ?_, ?_, ?_⟩
  · intro i
    have he := (abs_le.mp (hs.2 i i)).1
    rw [hb.diag] at he
    linarith
  · simpa only [hb.outer, sub_zero] using (hs.2 1 3).trans hr
  · simpa only [hb.first, sub_zero] using (hs.2 0 3).trans hr
  · simpa only [hb.second, sub_zero] using (hs.2 1 2).trans hr

/-- The bound splits into a constant and two integrable univariate functions. -/
theorem gramPair_taylor (hb : GramReference B) (hd : 128 ≤ d)
    (hc : 0 < c) (hC : 0 < C) (hw : ∀ j, c ≤ w j) (hw' : ∀ j, |w j| ≤ C)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 16) (hs : InCovBall B r S) (ht : InCovBall B r T)
    (he : 0 ≤ e) (hh : ∀ i j, |T i j - S i j| ≤ e) (u v : ℝ) :
    let A := gramPairSymbol w u v
    ‖arrayPhi A T - arrayPhi A S - arrayLinear A B (T - S)‖ ≤
      gramPairConstant c C * d * r * e * (1 + u ^ 2)⁻¹ * (1 + v ^ 2)⁻¹ := by
  let A := gramPairSymbol w u v
  let F := gramFrequency C u v
  let K := 768 * (1 + 16 * F) ^ 4 * (F / √d)
  let W := 1 / gramDenominator c u v ^ 16
  have hd' : 0 < d := by omega
  have hg (M) (hm : InCovBall B r M) : TransformBound A M W := by
    obtain ⟨h1,h2⟩ := hb.geometry hr' hm
    exact ⟨hm.1, h1, gramPairSymbol_decay hd h2 hm.1 hc hw _ _⟩
  have hi := (gramPairSymbol_scale hd' hC hw' u v).taylor hb.psd hr hg hs ht he hh
  rw [Fintype.card_fin] at hi
  refine hi.trans ?_
  calc
    2 * (d * K * r) * (d * K * e) * W =
        r * e * (2 * ((d : ℝ) * K) ^ 2 * W) := by ring
    _ = d * r * e * (2 * (768 ^ 2 * (1 + 16 * F) ^ 8 * F ^ 2) * W) := by
      unfold K
      rw [gramPair_scale_sq hd' F]
      ring
    _ ≤ _ := by
      have hp := mul_le_mul_of_nonneg_left (gramPair_envelope hc hC u v)
        (by positivity : 0 ≤ (d : ℝ) * r * e)
      exact hp.trans_eq (by ring)

end TMO
