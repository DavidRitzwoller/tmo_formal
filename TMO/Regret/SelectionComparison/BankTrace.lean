/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.Calibration.BankCalibration
public import TMO.Regret.SelectionComparison.AnchorCounts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The conditional mean and its sampling variation
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Matrix Real
namespace TMO
variable {b : Bounds} {n d s m : ℕ} {M : Model b n d s}

theorem Model.centered_operator (M : Model b n d s) :
    EuclideanBound M.centeredCov (b.C * (n * M.V)) := by
  refine euclideanBound_of_psd_upper M.centered_psd (mul_nonneg b.upper.le M.unitScale_pos.le) ?_
  intro x
  rw [← real_quadratic_apply, star_trivial]
  exact (le_abs_self _).trans (M.centered_upper x)

theorem Model.primary_weight_independent (M : Model b n d s) (δ : ℝ) :
    IndepFun primary (M.blockWeight δ (singletonBlock 0)) M.P :=
  (M.anchor_independent δ (singletonBlock 0)).comp (measurable_pi_apply 0) measurable_id

theorem Model.bankTrace_mean (M : Model b n d s) (hd : 0 < d) (δ : ℝ) :
    (∫ Y, M.bankTrace δ Y ∂M.P) = M.bankMean δ := by
  rw [bankMean, ← M.bankEstimate_zero]
  simp_rw [M.bankTrace_eq hd, M.bankEstimate_quadratic hd]
  exact ((M.blockWeight_choice δ (singletonBlock 0)).quadratic_mean M.primary_vector
    M.centered_psd (M.primary_weight_independent δ)).symm

theorem BankRegime.anchor_trace_variance (h : BankRegime M) (δ : ℝ)
    (e : Fin m ↪ Fin (d + 1)) :
    Var[fun Y ↦ (M.blockMask δ e Y * M.centeredCov).trace; M.P] ≤
      (n : ℝ) ^ 4 * (8 * (3 * b.C + 1) ^ 2 * M.V ^ 2 * M.regretRate ^ 2) := by
  have hv := (M.anchor_selection δ e).trace_sparse M.centered_psd.1 M.centered_row_abs
    (fun i k ↦ M.units.mat i k) M.sparse (M.anchor_cov_zero δ e)
  rw [Fintype.card_fin] at hv
  refine hv.trans ?_
  have ht := (div_le_iff₀ M.n_pos).mp h.support_rate
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 * n))
    (sq_nonneg ((3 * b.C + 1) * (n * M.V)))).trans_eq (by ring)

/-- The trace term of `eq: fixed bank oracle anchor approximation`. -/
theorem BankRegime.bankTrace_variance (h : BankRegime M) (δ : ℝ) :
    Var[M.bankTrace δ; M.P] ≤ 8 * (3 * b.C + 1) ^ 2 * M.V ^ 2 * M.regretRate ^ 2 := by
  have hn := M.n_pos
  have he := h.anchor_trace_variance δ (singletonBlock 0)
  simp_rw [M.blockMask_zero h.outcomes] at he
  unfold Model.bankTrace
  simp only [div_eq_mul_inv]
  rw [variance_mul_const]
  refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq ?_
  field_simp

theorem BankRegime.bankTrace_error (h : BankRegime M) (δ : ℝ) :
    (∫ Y, (M.bankTrace δ Y - M.bankMean δ) ^ 2 ∂M.P) ≤
      8 * (3 * b.C + 1) ^ 2 * M.V ^ 2 * M.regretRate ^ 2 := by
  have hm : Measurable (M.bankTrace δ) := by
    rw [show M.bankTrace δ = _ from funext (M.bankTrace_eq h.outcomes δ)]
    have ht := (M.blockWeight_choice δ (singletonBlock 0)).measurable
    simp only [trace, diag_apply, Matrix.mul_apply]
    fun_prop
  have ht := h.bankTrace_variance δ
  rw [variance_eq_integral hm.aemeasurable, M.bankTrace_mean h.outcomes] at ht
  exact ht

end TMO
