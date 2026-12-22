/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.CoupledScreen
public import TMO.Regret.Calibration.BankScaleLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer of the penalty and the primary deviation
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Filter Real
namespace TMO
variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {δ B : ℝ}

/-- One mean-square bound, uniform in the designation of the primary outcome. -/
def Model.TransferMoment (δ B : ℝ) : Prop :=
  ∀ j, (∫ Y, (estimate Y j δ - M.bankEstimate j δ Y) ^ 2 ∂M.P) ≤
    B * (M.V * M.regretRate) ^ 2

/-- The contrasts use uncentered differences. Center only the change of
the primary deviation as in `eq: fixed bank feasible oracle transfer`. -/
noncomputable def Model.transferEnergy (δ : ℝ) (Y : Data n d) : ℝ :=
  contrastLoss (b.c / 2) (fun j ↦ estimate Y j.succ δ - M.bankValues δ Y j)
    (estimate Y 0 δ - M.populationEstimate δ Y)
    (estimate Y 0 δ - M.populationEstimate δ Y - (M.V + M.bias δ - M.bankMean δ))

theorem Model.transfer_control (hd : 0 < d) (δ : ℝ) (Y : Data n d)
    (hq : ∀ j, b.c / 2 ≤ penaltyWeight Y j) :
    M.transferError δ Y ^ 2 ≤ M.transferEnergy δ Y := by
  let x (j : Fin d) := estimate Y j.succ δ - M.bankValues δ Y j
  let y := estimate Y 0 δ - M.populationEstimate δ Y
  have he := weightedRMS_reverse (fun i ↦ (half_pos b.lower).le.trans (hq i))
    (fun j ↦ estimate Y j.succ δ - estimate Y 0 δ)
    (fun j ↦ M.bankValues δ Y j - M.populationEstimate δ Y)
  have hx : |penalty Y δ - M.bankPenalty δ Y| ≤
      weightedRMS (penaltyWeight Y) (fun j ↦ x j - y) := by
    refine he.trans_eq ?_
    congr 1
    funext j
    exact sub_sub_sub_comm _ _ _ _
  exact (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (add_le_add le_rfl hx) 2).trans (contrastLoss_bound hd (half_pos b.lower) hq x y
      (y - (M.V + M.bias δ - M.bankMean δ)))

variable {M}

theorem Model.TransferMoment.primary (h : M.TransferMoment δ B) :
    (∫ Y, (estimate Y 0 δ - M.populationEstimate δ Y) ^ 2 ∂M.P) ≤
      B * (M.V * M.regretRate) ^ 2 := by
  simpa only [M.bankEstimate_zero] using h 0

theorem Model.TransferMoment.energy (h : M.TransferMoment δ B) (hd : 0 < d) :
    Integrable (M.transferEnergy δ) M.P ∧
      (∫ Y, M.transferEnergy δ Y ∂M.P) ≤
        (2 + 8 / (b.c / 2)) * B * (M.V * M.regretRate) ^ 2 := by
  let f (Y : Data n d) := estimate Y 0 δ - M.populationEstimate δ Y
  have hf : MemLp f 2 M.P := (M.memLp_estimate 0 δ).sub (M.memLp_populationEstimate δ)
  have he : M.V + M.bias δ - M.bankMean δ = M.P[f] := by
    rw [M.target_add_bias, Model.bankMean]
    exact (integral_sub ((M.memLp_estimate 0 δ).integrable one_le_two)
      ((M.memLp_populationEstimate δ).integrable one_le_two)).symm
  have hz : (∫ Y, (f Y - (M.V + M.bias δ - M.bankMean δ)) ^ 2 ∂M.P) ≤
      B * (M.V * M.regretRate) ^ 2 := by
    rw [he, ← variance_eq_integral hf.aemeasurable]
    exact (variance_le_expectation_sq hf.aestronglyMeasurable).trans h.primary
  rw [mul_assoc]
  exact expected_contrastLoss (X := fun Y j ↦ estimate Y j.succ δ - M.bankValues δ Y j)
    (Y := f) (Z := fun Y ↦ f Y - (M.V + M.bias δ - M.bankMean δ)) hd (half_pos b.lower)
    (fun j ↦ (M.memLp_estimate j.succ δ).sub (M.bankEstimate_lp j.succ δ))
    hf (hf.sub (memLp_const _)) (fun j ↦ h j.succ) h.primary hz

/-- Compare standard deviations by the same uncentered L² error. -/
theorem Model.TransferMoment.deviation (h : M.TransferMoment δ B) (hb : 0 ≤ B)
    (hr : 0 ≤ M.regretRate) :
    √(Var[fun Y ↦ estimate Y 0 δ; M.P]) ≤ √(Var[M.populationEstimate δ; M.P]) +
      √B * (M.V * M.regretRate) := by
  have hx := M.memLp_estimate 0 δ
  have hy := M.memLp_populationEstimate δ
  refine (sqrt_variance_comparison hx hy).trans (add_le_add le_rfl ?_)
  rw [lpNorm_two_eq_sqrt_integral (hx.sub hy).aestronglyMeasurable]
  refine (sqrt_le_sqrt h.primary).trans_eq ?_
  rw [sqrt_mul hb, sqrt_sq (mul_nonneg M.target_pos.le hr)]

end TMO
