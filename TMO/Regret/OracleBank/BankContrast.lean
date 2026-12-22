/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.OracleBank.BankMoments
public import TMO.Regret.Calibration.ContrastLoss
public import ELU.Probability.Conditional.GridMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A simultaneous upper bound for the population penalty
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Filter Real
namespace TMO
variable {b : Bounds} {n d s g : ℕ} {M : Model b n d s} {δ η : ℝ}

noncomputable def Model.contrastEnergy (M : Model b n d s) (δ : ℝ) (Y : Data n d) : ℝ :=
  contrastLoss (b.c / 2) (fun j ↦ M.bankValues δ Y j - M.bankMean δ)
    (M.populationEstimate δ Y - M.bankMean δ) (M.populationEstimate δ Y - M.bankMean δ)

noncomputable def Bounds.contrastFactor (b : Bounds) : ℝ :=
  (2 + 8 / (b.c / 2)) * b.bankMomentFactor * (3 * exp 1 + 1)

theorem Bounds.contrastFactor_nonneg (b : Bounds) : 0 ≤ b.contrastFactor := by
  have := b.lower
  have := b.bankMomentFactor_nonneg
  unfold contrastFactor
  positivity

theorem Model.contrast_control (M : Model b n d s) (hd : 0 < d) (δ : ℝ) (Y : Data n d)
    (hq : ∀ j, b.c / 2 ≤ penaltyWeight Y j) :
    (|M.populationEstimate δ Y - M.bankMean δ| + M.bankPenalty δ Y) ^ 2 ≤
      M.contrastEnergy δ Y := by
  have he := contrastLoss_bound hd (half_pos b.lower) hq
    (fun j ↦ M.bankValues δ Y j - M.bankMean δ)
    (M.populationEstimate δ Y - M.bankMean δ) (M.populationEstimate δ Y - M.bankMean δ)
  simpa only [sub_sub_sub_cancel_right] using! he

theorem BankRegime.contrast_moment (h : BankRegime M) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hη : η ≤ 1) (hs : δ ∈ M.thresholds η) :
    Integrable (M.contrastEnergy δ) M.P ∧
      (∫ Y, M.contrastEnergy δ Y ∂M.P) ≤
        b.contrastFactor * (M.V * (M.V ^ (η / 2) + M.regretRate)) ^ 2 := by
  have h0 := h.member_moment hδ 0
  rw [M.bankEstimate_zero] at h0
  have hp := (M.memLp_populationEstimate δ).sub (memLp_const (M.bankMean δ))
  have he := expected_contrastLoss (X := fun Y j ↦ M.bankValues δ Y j - M.bankMean δ)
    (Y := fun Y ↦ M.populationEstimate δ Y - M.bankMean δ)
    (Z := fun Y ↦ M.populationEstimate δ Y - M.bankMean δ)
    h.outcomes (half_pos b.lower)
    (fun j ↦ (M.bankEstimate_moments h.outcomes j.succ δ 2 (by simp)).sub (memLp_const _))
    hp hp (fun j ↦ h.member_moment hδ j.succ) h0 h0
  refine ⟨he.1, he.2.trans ?_⟩
  have hv := M.target_pos
  have ha : M.H δ 1 0 + M.regretRate ^ 2 ≤
      (3 * exp 1 + 1) * (M.V ^ (η / 2) + M.regretRate) ^ 2 := by
    have hh := M.rare_probability h.toCorrectionRegime hη hs
    have hr := h.rate_nonneg
    have h1 : M.V ^ η ≤ (M.V ^ (η / 2) + M.regretRate) ^ 2 := by
      have hx : (M.V ^ (η / 2)) ^ 2 = M.V ^ η := by
        rw [← Real.rpow_mul_natCast hv.le]
        norm_num
      exact hx.symm.le.trans (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hr) 2)
    rw [add_mul, one_mul]
    exact add_le_add (hh.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
      (pow_le_pow_left₀ hr (le_add_of_nonneg_left (by positivity)) 2)
  have hc := b.lower
  have hm := b.bankMomentFactor_nonneg
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ b.bankMomentFactor * M.V ^ 2))
    (by positivity : 0 ≤ 2 + 8 / (b.c / 2))).trans_eq ?_
  unfold Bounds.contrastFactor
  ring

end TMO
