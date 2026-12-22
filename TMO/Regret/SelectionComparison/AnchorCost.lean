/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.SelectionComparison.BankTrace
public import TMO.Regret.SelectionComparison.SelectionCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The population-screen comparison at the variance scale
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Matrix Real
namespace TMO
variable {b : Bounds} {n d s m l : ℕ} {M : Model b n d s} {δ α : ℝ}

/-- The coefficient of the squared regret rate after holding a block out. -/
noncomputable def Bounds.anchorV (b : Bounds) (m : ℕ) : ℝ :=
  2 * b.C ^ 2 * (b.crossSecond m (1 / 8) + 2)

/-- The coefficient of the squared rate for replacing one block by another. -/
noncomputable def Bounds.anchorR (b : Bounds) (m l : ℕ) (α : ℝ) : ℝ :=
  32 * (3 * b.C + 1) ^ 2 + ((3 * b.C + 1) * (b.crossFirst m + b.crossFirst l)) ^ 2 +
    2 * b.C ^ 2 * (b.crossSecond m α + b.crossSecond l α + 2)

theorem Bounds.anchorV_nonneg (b : Bounds) (m : ℕ) : 0 ≤ b.anchorV m := by
  have := b.crossSecond_nonneg m (α := 1 / 8) (by norm_num)
  unfold anchorV
  positivity

theorem Bounds.anchorR_nonneg (b : Bounds) (m l : ℕ) (ha : 0 < α) :
    0 ≤ b.anchorR m l α := by
  have hm := b.crossSecond_nonneg m ha
  have hl := b.crossSecond_nonneg l ha
  unfold anchorR
  positivity

theorem BankRegime.anchor_variance_bound (h : BankRegime M)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4)) (e : Fin m ↪ Fin (d + 1)) :
    M.anchorVariance δ e ≤ M.V ^ 2 *
      (4 * b.C ^ 2 * M.H δ 1 0 + b.anchorV m * M.regretRate ^ 2) := by
  have hn := M.n_pos
  have hv := ((M.anchor_selection δ e).expected_variance M.centered_operator).trans
    (mul_le_mul_of_nonneg_left (h.anchor_selected hδ e) (by positivity))
  unfold Model.anchorVariance Model.blockWeight
  simp_rw [quadraticVariance_scale]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans_eq ?_
  unfold Bounds.anchorV
  field_simp
  ring

/-- Separation of the trace and conditional variance contributions. -/
theorem BankRegime.anchor_cost_bound (h : BankRegime M)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (e : Fin m ↪ Fin (d + 1)) (f : Fin l ↪ Fin (d + 1)) (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    M.anchorCost δ e f ≤ M.V ^ 2 *
      (32 * b.C ^ 2 * α * M.H δ 1 0 + b.anchorR m l α * M.regretRate ^ 2) := by
  have hn := M.n_pos
  have hq := mul_nonneg (add_nonneg (b.crossFirst_nonneg m) (b.crossFirst_nonneg l))
    h.rate_nonneg
  have he := TMO.SelectionMatrix.expected_cost (M.anchor_selection δ e) (M.anchor_selection δ f)
    M.centered_operator M.centered_psd.1 M.centered_row_abs hq
    (h.anchor_pair_uniform hδ e f) (h.anchor_changed hδ e f ha ha')
    (h.anchor_trace_variance δ e) (h.anchor_trace_variance δ f)
  rw [Fintype.card_fin] at he
  unfold Model.anchorCost Model.blockWeight
  simp_rw [← smul_sub, quadraticCost_scale]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  unfold Bounds.anchorR
  field_simp
  ring

end TMO
