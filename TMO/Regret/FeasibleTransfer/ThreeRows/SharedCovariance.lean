/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.SharedMargins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed change of two Gaussian threshold covariances with a common row
-/

@[expose] public section
open MeasureTheory Matrix Real
open ELU
namespace TMO

variable {d : ℕ} {w : Fin d → ℝ} {c C r e z δ : ℝ}
  {T S U V : Matrix (Fin 4) (Fin 4) ℝ}

/-- The four choices of the two pairs of observations. -/
structure SharedEndpoints (r e z : ℝ) (T S U V : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  first : SharedStep r e T S
  second : SharedStep r e U V
  other : ∀ i j, |T i j - U i j| ≤ e
  margins : GramMargins T S U V
  common : T 0 2 - S 0 2 - (U 0 2 - V 0 2) = z

noncomputable def sharedGramCost (c C a : ℝ) :=
  rectangleCost a * (2 * gramPairConstant c C) + 1152 ^ 2

theorem sharedGramCost_nonneg (c C a : ℝ) : 0 ≤ sharedGramCost c C a :=
  add_nonneg (mul_nonneg (rectangleCost_nonneg _) (mul_nonneg (by norm_num)
    (gramPairConstant_nonneg _ _))) (sq_nonneg _)

theorem weightedGramCov_nonpos_threshold {I : Type*} [Fintype I] [DecidableEq I]
    (w : Fin d → ℝ) (hδ : δ ≤ 0) (A : Matrix I I ℝ) (i j k l : I) :
    weightedGramCov w δ A i j k l = 0 := by
  have := centeredArrayLaw_probability (Fin d) A
  have h (u v : I) : weightedGramEvent w δ u v = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ hδ.trans (abs_nonneg _)
  simp [weightedGramCov, eventCov, h, probReal_univ]

theorem SharedEndpoints.margin_product (h : SharedEndpoints r e z T S U V)
    (hd : 1 ≤ d) (w : Fin d → ℝ) (δ : ℝ) (hr : r ≤ 1 / 16) (he : e ≤ r) :
    |(gramMargin w δ T 0 1 - gramMargin w δ U 0 1) *
      (gramMargin w δ T 2 3 - gramMargin w δ S 2 3)| ≤ 1152 ^ 2 * d * r * e := by
  have hl : sharedReference 0 1 = 0 := by
    norm_num [sharedReference, sharedTuple, Matrix.one_apply]
  have hu : sharedReference 2 3 = 0 := by
    norm_num [sharedReference, sharedTuple, Matrix.one_apply]
  have ht := h.first.first
  have he' : e ≤ 1 / 4 := by linarith
  have h0 := gramMargin_change hd w δ sharedReference_gram hl hr ht h.second.first he' h.other
  have h1 := gramMargin_change hd w δ sharedReference_gram hu hr ht h.first.second he'
    h.first.change
  have hp : 0 ≤ e := (abs_nonneg _).trans (h.other 0 0)
  rw [abs_mul]
  refine (mul_le_mul h0 h1 (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = 1152 ^ 2 * (d : ℝ) * e * e := by
      rw [show 1152 * e * √d * (1152 * e * √d) = 1152 ^ 2 * √d ^ 2 * e * e by ring,
        sq_sqrt (Nat.cast_nonneg _)]
    _ ≤ _ := by gcongr

/-- A uniform first-order expansion of the mixed covariance change at a duplicated row. -/
theorem sharedGramCov_change (hd : 128 ≤ d) (hc : 0 < c) (hC : 0 < C)
    (hw : ∀ j, c ≤ w j) (hw' : ∀ j, |w j| ≤ C) (δ : ℝ) :
    ∃ χ : ℝ, |χ| ≤ rectangleCost (δ * √d) * (gramChordConstant c C * d) ∧
      ∀ {r e z : ℝ} {T S U V : Matrix (Fin 4) (Fin 4) ℝ},
        0 ≤ e → e ≤ r → r ≤ 1 / 16 → SharedEndpoints r e z T S U V →
        |weightedGramCov w δ T 0 1 2 3 - weightedGramCov w δ S 0 1 2 3 -
          (weightedGramCov w δ U 0 1 2 3 - weightedGramCov w δ V 0 1 2 3) - z * χ| ≤
          sharedGramCost c C (δ * √d) * d * r * e := by
  have hd' : 0 < d := by omega
  rcases le_or_gt δ 0 with hδ | hδ
  · have h0 := gramChordConstant_nonneg c C
    have h1 := rectangleCost_nonneg (δ * √d)
    refine ⟨0, by rw [abs_zero]; positivity, ?_⟩
    intro r e z T S U V he her _ _
    have := he.trans her
    have := sharedGramCost_nonneg c C (δ * √d)
    simp only [weightedGramCov_nonpos_threshold w hδ, sub_zero, mul_zero, abs_zero]
    positivity
  obtain ⟨χ,hχ,h⟩ := sharedGramSquare_change hd hc hC hw hw'
    (show 0 < δ * √d by positivity)
  refine ⟨χ,hχ,?_⟩
  intro r e z T S U V he her hr H
  have ht := H.first.first.1
  have hs := H.first.second.1
  have hu := H.second.first.1
  have hv := H.second.second.1
  have hm := H.margins.mixed ht.1 hs.1 hu.1 hv.1 H.common
  have hj := h (he.trans her) hr he H.first H.second hm
  rw [H.margins.identity hd' w δ ht hs hu hv, sub_right_comm _ _ (z * χ)]
  refine ((abs_sub _ _).trans (add_le_add hj (H.margin_product hd' w δ hr her))).trans_eq ?_
  unfold sharedGramCost
  ring

end TMO
