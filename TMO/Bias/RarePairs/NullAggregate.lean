/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.RarePairs.NullMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Aggregating the remainder on original spatial nulls

Both the local quadratic term and the complementary third-moment
term have the order in `eq: feasible null pair aggregate`.
-/

@[expose] public section
open MeasureTheory ELU Real Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η δ : ℝ} (M : Model b n d s)

noncomputable def Bounds.nullInner (b : Bounds) : ℝ :=
  16512 * exp 1 * (3 * exp 1) * b.exponentialConstant (2 * b.C + 1)

noncomputable def Bounds.nullOuter (b : Bounds) : ℝ :=
  ((8 + 17 * (24 * exp 1)) / (1 / 8) ^ 2) *
    (√3 * b.C ^ 2 * (9 * b.momentConstant) ^ 3)

theorem Bounds.nullInner_nonneg (b : Bounds) : 0 ≤ b.nullInner := by
  have := b.exponentialConstant_nonneg (2 * b.C + 1)
  unfold nullInner
  positivity

theorem Bounds.nullOuter_nonneg (b : Bounds) : 0 ≤ b.nullOuter := by
  have := b.momentConstant_pos
  unfold nullOuter
  positivity

theorem Model.null_outer_le (h : CorrectionRegime M) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    ((1 / (1 / 8) + 17 * |M.β δ|) / (1 / 8) ^ 2) *
      (√3 * b.C ^ 2 * (M.perturbationSize * 3) ^ 3) ≤
        b.nullOuter * (M.V ^ (2 + η) * M.level ^ 2) := by
  have hl := M.level_one h.log
  have hv := M.target_pos
  have hm := M.perturbationSize_pos
  have ht := M.rare_beta h h1 hδ
  have hv1 : M.V ≤ 1 := M.inverse_log_exp ▸ (exp_le_one_iff.mpr (by linarith [h.log] :
    -log M.V⁻¹ ≤ 0))
  have he : |M.β δ| ≤ 24 * exp 1 * M.level ^ 2 := by
    refine ht.trans ?_
    have hh := mul_le_mul (rpow_le_one hv.le hv1 h0)
      (show M.level ≤ M.level ^ 2 by nlinarith) (by linarith) zero_le_one
    rw [one_mul] at hh
    rw [mul_assoc (24 * exp 1)]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hc : 1 / (1 / 8) + 17 * |M.β δ| ≤ (8 + 17 * (24 * exp 1)) * M.level ^ 2 := by
    nlinarith only [he, show 1 ≤ M.level ^ 2 by nlinarith]
  have hp : M.V ^ 3 ≤ M.V ^ (2 + η) := by
    rw [Real.rpow_add hv, Real.rpow_two, pow_succ]
    have hf := M.floor_le h.log h1
    rw [M.inverse_log_exp] at hf
    exact mul_le_mul_of_nonneg_left hf (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (sq_nonneg _))
    (by positivity : 0 ≤ √3 * b.C ^ 2 * (M.perturbationSize * 3) ^ 3)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp (sq_nonneg M.level)) b.nullOuter_nonneg)
  unfold Bounds.nullOuter perturbationSize
  ring

theorem Model.null_pair_bound (h : CorrectionRegime M) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) (i k : Fin n) (hn : M.units.mat i k = 0) :
    (∫ Y, |primaryProduct i k Y| * |M.HRemainder i k δ Y| ∂M.P) ≤
      (b.nullInner + b.nullOuter) * (M.V ^ (2 + η) * M.level ^ 2) := by
  refine (M.null_pair_raw h h1 hδ i k hn).trans ?_
  rw [add_mul]
  refine add_le_add (le_of_eq ?_) (M.null_outer_le h h0 h1 hδ)
  rw [Real.rpow_add M.target_pos, Real.rpow_two]
  unfold Bounds.nullInner
  ring

/-- Part (iii) of the signed feasible-selection calculation. -/
theorem Model.null_selection (h : CorrectionRegime M) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    |M.nullEffect δ| ≤ 2 * (b.nullInner + b.nullOuter) *
      (M.V ^ (2 + η) * (d * log M.V⁻¹ + log M.V⁻¹ ^ 2)) := by
  let f (i k : Fin n) := if M.units.mat i k = 0 then
    ∫ Y, primaryProduct i k Y * M.HRemainder i k δ Y ∂M.P else 0
  let C := b.nullInner + b.nullOuter
  have hC : 0 ≤ C := add_nonneg b.nullInner_nonneg b.nullOuter_nonneg
  have hv := M.target_pos
  have hh (i k : Fin n) : |f i k| ≤ C * (M.V ^ (2 + η) * M.level ^ 2) := by
    unfold f
    split
    · rename_i hn
      exact (abs_integral_mul_le_abs _ _ _).trans (M.null_pair_bound h h0 h1 hδ i k hn)
    · rw [abs_zero]; positivity
  have hr := abs_double_sum_le_of_rows f fun i ↦
    sum_le_sum (s := univ) fun k _ ↦ hh i k
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hr
  have hn := M.n_pos
  rw [nullEffect, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
  refine (div_le_div_of_nonneg_right hr (sq_nonneg _)).trans ?_
  have ht : M.level ^ 2 ≤ 2 * (d * log M.V⁻¹ + log M.V⁻¹ ^ 2) :=
    (quadraticLevel_sq d (zero_le_one.trans h.log)).2
  calc
    _ = C * (M.V ^ (2 + η) * M.level ^ 2) := by field_simp
    _ ≤ C * (M.V ^ (2 + η) * (2 * (d * log M.V⁻¹ + log M.V⁻¹ ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) hC
    _ = _ := by unfold C; ring

end TMO
