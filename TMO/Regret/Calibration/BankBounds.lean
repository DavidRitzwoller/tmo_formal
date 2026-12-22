/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.Calibration.ScaleProbability
public import TMO.Regret.FeasibleTransfer.TransferProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Calibration from the coupled mean-square bound
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Filter Real
namespace TMO
variable {b : Bounds} {n d s g : ℕ} {M : Model b n d s} {δ B : ℝ}
  {T : Type*} {A : ModelArray b T} {l : Filter T}

/-- This is the remaining moment input in the proof of the fixed-bank
feasible-oracle comparison. The multiplier is common to the grid. -/
def ModelArray.TransferBounds (A : ModelArray b T) (l : Filter T) (G : Grid g) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in l, ∀ j, (A.law t).TransferMoment ((A.law t).thresholdAt G j) B

/-- Supply the four inequalities for the oracle comparison and transfer
in one event. A common multiplier works for both regrets. -/
theorem RegretRates.bank_bounds_of_transfer (h : RegretRates A l) (G : Grid g)
    (ht : A.TransferBounds l G) : A.BankBounds l G := by
  intro ε he H _
  obtain ⟨B,hb,hm⟩ := ht
  let u := ε / 2 / 2
  have hu : 0 < u := half_pos (half_pos he)
  have hf := b.scaleFactor_pos
  let β := penaltyGap H (1 / 8) / 2 / b.scaleFactor
  have hβ : 0 < β := div_pos (half_pos (penaltyGap_pos (by norm_num) H)) hf
  obtain ⟨S,hS,h₁⟩ := h.scale_probability G hu
  obtain ⟨P,hP,h₂⟩ := h.anchor_probability G hu hβ
  obtain ⟨Q,hQ,h₃⟩ := h.contrast_probability G hu
  obtain ⟨U,hU,h₄⟩ := h.transfer_probability G hu hb hm
  let K := 1 + β * S + P + Q + U
  have hk : 0 < K := by unfold K; positivity
  have hK : 1 ≤ K ∧ β * S + P ≤ K ∧ Q ≤ K ∧ U ≤ K := by
    unfold K
    have := mul_pos hβ hS
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hD := b.deviationFactor_nonneg B hS.le
  refine ⟨K,1 / 8,b.deviationFactor B S,hk,by norm_num,hD,?_⟩
  have hE := (h₁.both h₂).both (h₃.both h₄)
  refine hE.imp ?_
  filter_upwards [h.bankRegime, h.threshold_small G, hm] with t hr hd hmt
  rintro Y ⟨⟨hs,ha⟩,hc,hw⟩ j
  let M := A.law t
  let δ := M.thresholdAt G j
  have hv := M.target_pos
  have hp := hr.rate_nonneg
  have hz := mul_nonneg hv.le hp
  have hs' : M.V * √(M.H δ 1 0) ≤ b.scaleFactor * M.bankScale δ Y +
      S * (M.V * M.regretRate) := hs j
  refine ⟨(ha j).trans ?_, (hc j).trans ?_, (hw j).trans ?_,
    (hr.transfer_deviation (hd j) hb (hmt j) Y hS.le hs').trans ?_⟩
  · have hgap : β * b.scaleFactor = penaltyGap H (1 / 8) / 2 := div_mul_cancel₀ _ hf.ne'
    refine (add_le_add (mul_le_mul_of_nonneg_left hs' hβ.le) le_rfl).trans ?_
    rw [mul_add, ← mul_assoc, hgap]
    linarith only [mul_le_mul_of_nonneg_right hK.2.1 hz]
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK.2.2.1
      (add_nonneg (rpow_nonneg hv.le _) hp)) hv.le
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK.2.2.2 hp) hv.le
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hp hK.1) hv.le)) hD

end TMO
