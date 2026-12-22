/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.RepeatedIndices.TransferCrossing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorb the repeated-pair costs into the regret rate
-/

@[expose] public section
open ELU MeasureTheory Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {M : Model b n d s}

theorem BankRegime.dimension_sq (h : BankRegime M) :
    (d : ℝ) * M.V ≤ M.regretRate ^ 2 :=
  (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) M.target_pos.le)
    (one_le_pow₀ h.log)).trans (M.regret_controls h.log).2.1

theorem BankRegime.sqrt_log_sq (h : BankRegime M) : √M.V * log M.V⁻¹ ≤ M.regretRate ^ 2 := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.outcomes
  have hp := M.target_pos
  have ha : √(d * M.V) ≤ M.regretRate := (sqrt_le_sqrt h.dimension_sq).trans_eq
    (sqrt_sq h.rate_nonneg)
  rw [sqrt_mul (by positivity)] at ha
  have hb := (M.regret_controls h.log).2.2.1
  have hc := zero_le_one.trans h.log
  refine le_trans (le_of_eq ?_) ((mul_le_mul ha hb (by positivity) h.rate_nonneg).trans_eq
    (sq _).symm)
  have hd' : 0 < √d := zero_lt_one.trans_le (one_le_sqrt.mpr hd)
  field_simp

noncomputable def Bounds.transferConstant (b : Bounds) :=
  4 * (2 * (768 * b.C / √(b.c ^ 2 * (b.c / 2))) * 2 + 5)

theorem Bounds.transferConstant_pos (b : Bounds) : 0 < b.transferConstant := by
  have := b.upper
  unfold transferConstant
  positivity

theorem Model.transfer_factor_rate (M : Model b n d s) (h : TransferRegime M) :
    M.transferFactor * M.V ≤ b.transferConstant * M.regretRate ^ 2 := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.outcomes
  have hu := (mul_le_mul_of_nonneg_right (sqrt_le_self_iff.mpr (.inr hd)) M.target_pos.le).trans
    h.dimension_sq
  have he : log M.V⁻¹ / √M.V * M.V = √M.V * log M.V⁻¹ := by
    have hp := M.target_pos
    field_simp
    rw [sq_sqrt hp.le, mul_comm]
  have hh : (√d + log M.V⁻¹ / √M.V) * M.V ≤ 2 * M.regretRate ^ 2 := by
    rw [add_mul, he, two_mul]
    exact add_le_add hu h.sqrt_log_sq
  have := b.upper
  have hl := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 768 * b.C / √(b.c ^ 2 * (b.c / 2)))
  unfold transferFactor gramMultiplier Bounds.transferConstant
  linarith only [hl, h.target_sq]

theorem Model.changeMean_power (M : Model b n d s) (δ : ℝ) (i j k l : Fin n) (m : ℕ)
    {F : ℝ} (hF : 0 ≤ F)
    (hu : ∀ Y, |M.changeCov δ i j k l (primary Y)| ≤ F * M.loadMax i j k l Y ^ m) :
    |M.changeMean δ i j k l| ≤ F * (b.loadMoment m * M.V ^ m) := by
  have hm := (M.primaryFourth_moments i j k l).abs.mul ((M.loadMax_moments i j k l).pow m)
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (M.changeProduct_integrable δ i j k l).abs
      (hm.integrable.const_mul F) ?_).trans ?_)
  · intro Y
    change |M.changeProduct δ i j k l Y| ≤ _
    rw [changeProduct, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hu Y) (abs_nonneg _)).trans_eq (by ring)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (M.weighted_loadMax i j k l m) hF

end TMO
