/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.SelectionComparison.AnchorCost
public import ELU.Statistics.Selection.QuadraticMixture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second moments for each population estimate about the primary mean
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Matrix Real
namespace TMO
variable {b : Bounds} {n d s : ℕ} {M : Model b n d s} {δ : ℝ}

/-- Common upper bound for the second moment of any member of the bank. -/
noncomputable def Bounds.bankVarianceFactor (b : Bounds) : ℝ :=
  4 * b.C ^ 2 + b.anchorV 1 + 8 * (3 * b.C + 1) ^ 2

noncomputable def Bounds.bankMomentFactor (b : Bounds) : ℝ :=
  b.bankVarianceFactor + ((3 * b.C + 1) * b.crossFirst 1) ^ 2

theorem Bounds.bankVarianceFactor_nonneg (b : Bounds) : 0 ≤ b.bankVarianceFactor := by
  have := b.anchorV_nonneg 1
  unfold bankVarianceFactor
  positivity

theorem Bounds.bankMomentFactor_nonneg (b : Bounds) : 0 ≤ b.bankMomentFactor :=
  add_nonneg b.bankVarianceFactor_nonneg (sq_nonneg _)

theorem Model.member_independent (M : Model b n d s) (δ : ℝ) (p : Fin (d + 1)) :
    IndepFun (fun Y : Data n d ↦ center (Y p)) (M.blockWeight δ (singletonBlock p)) M.P :=
  (M.anchor_independent δ (singletonBlock p)).comp (measurable_pi_apply 0) measurable_id

theorem Model.member_mean (M : Model b n d s) (hd : 0 < d) (δ : ℝ) (p : Fin (d + 1)) :
    (∫ Y, M.bankEstimate p δ Y ∂M.P) =
      (∫ Y, (M.blockMask δ (singletonBlock p) Y * M.centeredCov).trace ∂M.P) / (n : ℝ) ^ 2 := by
  have ht := (M.blockWeight_choice δ (singletonBlock p)).quadratic_mean
    (M.centered_array.column p (M.outcomes.diagonal p)) M.centered_psd (M.member_independent δ p)
  simp_rw [M.bankEstimate_quadratic hd, ht, blockWeight, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [integral_const_mul, div_eq_inv_mul]

theorem BankRegime.member_mean_difference (h : BankRegime M)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4)) (p : Fin (d + 1)) :
    |(∫ Y, M.bankEstimate p δ Y ∂M.P) - M.bankMean δ| ≤
      (3 * b.C + 1) * b.crossFirst 1 * M.V * M.regretRate := by
  have hn := M.n_pos
  have ht := (M.anchor_selection δ (singletonBlock p)).trace_mean_change
    (M.anchor_selection δ (singletonBlock 0)) M.centered_psd.1 M.centered_row_abs
    (mul_nonneg (b.crossFirst_nonneg 1) h.rate_nonneg)
    (fun i k ↦ by rw [M.anchorEvent_zero h.outcomes]; exact h.anchor_uniform hδ _ i k)
  rw [Fintype.card_fin] at ht
  rw [Model.bankMean, ← M.bankEstimate_zero, M.member_mean h.outcomes,
    M.member_mean h.outcomes, ← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hn)]
  exact (div_le_div_of_nonneg_right ht (sq_nonneg _)).trans_eq (by field_simp)

theorem BankRegime.member_variance (h : BankRegime M)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4)) (p : Fin (d + 1)) :
    Var[M.bankEstimate p δ; M.P] ≤
      b.bankVarianceFactor * M.V ^ 2 * (M.H δ 1 0 + M.regretRate ^ 2) := by
  have hn := M.n_pos
  have he := (M.blockWeight_choice δ (singletonBlock p)).variance_decomposition
    (M.centered_array.column p (M.outcomes.diagonal p)) M.centered_psd (M.member_independent δ p)
  have hv : Var[fun Y ↦ (M.blockWeight δ (singletonBlock p) Y * M.centeredCov).trace; M.P] ≤
      8 * (3 * b.C + 1) ^ 2 * M.V ^ 2 * M.regretRate ^ 2 := by
    simp only [Model.blockWeight, Matrix.smul_mul, trace_smul, smul_eq_mul]
    rw [variance_const_mul]
    exact (mul_le_mul_of_nonneg_left (h.anchor_trace_variance δ _) (sq_nonneg _)).trans_eq
      (by field_simp)
  rw [show M.bankEstimate p δ = _ from funext (M.bankEstimate_quadratic h.outcomes p δ), he]
  refine (add_le_add hv (h.anchor_variance_bound hδ _)).trans ?_
  have hp := (M.H_range δ 1 0).1
  have ha := b.anchorV_nonneg 1
  unfold Bounds.bankVarianceFactor
  linarith only [show 0 ≤ (b.anchorV 1 + 8 * (3 * b.C + 1) ^ 2) * M.V ^ 2 *
    M.H δ 1 0 by positivity, show 0 ≤ 4 * b.C ^ 2 * M.V ^ 2 * M.regretRate ^ 2 by positivity]

theorem BankRegime.member_moment (h : BankRegime M) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (p : Fin (d + 1)) :
    (∫ Y, (M.bankEstimate p δ Y - M.bankMean δ) ^ 2 ∂M.P) ≤
      b.bankMomentFactor * M.V ^ 2 * (M.H δ 1 0 + M.regretRate ^ 2) := by
  rw [square_about_target (M.bankEstimate_moments h.outcomes p δ 2 (by simp))]
  have hm := pow_le_pow_left₀ (abs_nonneg _) (h.member_mean_difference hδ p) 2
  rw [sq_abs] at hm
  refine (add_le_add (h.member_variance hδ p) hm).trans ?_
  have hp := (M.H_range δ 1 0).1
  unfold Bounds.bankMomentFactor
  linarith only [show 0 ≤ ((3 * b.C + 1) * b.crossFirst 1) ^ 2 *
    M.V ^ 2 * M.H δ 1 0 by positivity]

end TMO
