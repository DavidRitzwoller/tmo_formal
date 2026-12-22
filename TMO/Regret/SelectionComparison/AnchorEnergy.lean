/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.SelectionComparison.AnchorCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Calibration of the bank mean and dispersion
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Matrix Real
namespace TMO
variable {b : Bounds} {n d s m : ℕ} {M : Model b n d s} {δ α : ℝ}

/-- A square majorant of the three terms used in the anchor approximation. -/
noncomputable def Model.anchorEnergy (M : Model b n d s) (δ : ℝ) (Y : Data n d) : ℝ :=
  3 * (blockLoss (M.bankValues δ Y) (M.bankTrace δ Y) (M.bankScale δ Y ^ 2) +
    (M.bankTrace δ Y - M.bankMean δ) ^ 2)

theorem Model.anchorError_sq (M : Model b n d s) (δ : ℝ) (Y : Data n d) :
    M.anchorError (1 / 8) δ Y ^ 2 ≤ M.anchorEnergy δ Y := by
  let x := M.bankValues δ Y
  let t := M.bankTrace δ Y
  let u := M.bankMean δ
  let a := max 0 (M.bankScale δ Y ^ 2 / 8 - sampleSpread x)
  have ha : 0 ≤ a := le_max_left _ _
  have he (r s t : ℝ) : (r + s + t) ^ 2 ≤ 3 * (r ^ 2 + s ^ 2 + t ^ 2) := by
    nlinarith only [sq_nonneg (r - s), sq_nonneg (s - t), sq_nonneg (t - r)]
  unfold anchorError
  rw [one_div, inv_mul_eq_div]
  apply (he |t - sampleMean x| (√a) |t - u|).trans
  rw [sq_abs, Real.sq_sqrt ha, sq_abs, sub_sq_comm t (sampleMean x)]
  exact le_rfl

theorem Model.trace_lp (M : Model b n d s) (hd : 0 < d) (δ : ℝ) :
    MemLp (M.bankTrace δ) 2 M.P := by
  rw [show M.bankTrace δ = _ from funext (M.bankTrace_eq hd δ)]
  exact (M.blockWeight_choice δ (singletonBlock 0)).moments
    (fun a ↦ (a * M.centeredCov).trace) 2 (by simp)

theorem Model.blockLoss_integrable (M : Model b n d s) (hd : 0 < d) (δ : ℝ) :
    Integrable (fun Y ↦ blockLoss (M.bankValues δ Y) (M.bankTrace δ Y)
      (M.bankScale δ Y ^ 2)) M.P := by
  refine integrable_blockLoss (X := M.bankValues δ) (t := M.bankTrace δ)
    (v := fun Y ↦ M.bankScale δ Y ^ 2)
    (fun j ↦ M.bankEstimate_moments hd j.succ δ 2 (by simp)) (M.trace_lp hd δ) ?_
  simp_rw [M.bankScale_sq hd]
  exact ((M.blockWeight_choice δ (singletonBlock 0)).moments
    (fun a ↦ quadraticVariance a M.centeredCov)).integrable

theorem Model.anchorEnergy_integrable (M : Model b n d s) (hd : 0 < d) (δ : ℝ) :
    Integrable (M.anchorEnergy δ) M.P :=
  ((M.blockLoss_integrable hd δ).add
    (((M.trace_lp hd δ).sub (memLp_const (M.bankMean δ))).integrable_sq)).const_mul _

noncomputable def Bounds.bankRemainder (b : Bounds) (m : ℕ) (α : ℝ) : ℝ :=
  3 * (8 * b.anchorR 1 m α + 72 * (b.C ^ 2 / m) * b.anchorV m + 8 * (3 * b.C + 1) ^ 2)

theorem Bounds.bankRemainder_nonneg (b : Bounds) (m : ℕ) (ha : 0 < α) :
    0 ≤ b.bankRemainder m α := by
  have h1 := b.anchorR_nonneg 1 m ha
  have h2 := b.anchorV_nonneg m
  unfold bankRemainder
  positivity

/-- At a fixed block size and crossing tolerance the residual term
multiplies the squared regret rate. -/
theorem BankRegime.anchor_energy (h : BankRegime M) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hm : 0 < m) (hd : m ≤ d) (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    (∫ Y, M.anchorEnergy δ Y ∂M.P) ≤ M.V ^ 2 *
      ((768 * b.C ^ 2 * α + 864 * b.C ^ 4 / m) * M.H δ 1 0 +
        b.bankRemainder m α * M.regretRate ^ 2) := by
  have he := M.bank_block_loss hm hd δ
    (fun e p ↦ h.anchor_cost_bound hδ (singletonBlock p) e ha ha')
    (fun e ↦ h.anchor_variance_bound hδ e)
  unfold Model.anchorEnergy
  have hi : Integrable (fun Y ↦ (M.bankTrace δ Y - M.bankMean δ) ^ 2) M.P :=
    ((M.trace_lp h.outcomes δ).sub (memLp_const (M.bankMean δ))).integrable_sq
  rw [integral_const_mul, integral_add (M.blockLoss_integrable h.outcomes δ) hi]
  refine (mul_le_mul_of_nonneg_left (add_le_add he (h.bankTrace_error δ)) (by norm_num :
    (0 : ℝ) ≤ 3)).trans_eq ?_
  unfold Bounds.bankRemainder
  ring

end TMO
