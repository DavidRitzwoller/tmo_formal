/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.OracleBank.BankRateBounds
public import ELU.Statistics.Covariance.ResidualGramTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common perturbation width for a fixed block and the primary screen
-/

@[expose] public section
open ELU Real
namespace TMO
variable {b : Bounds} {n d s : ℕ} {M : Model b n d s}

noncomputable def Bounds.bankWindow (b : Bounds) (m : ℕ) : ℝ :=
  gramChangeConstant m b.c b.C + m + (gramChangeConstant 1 b.c b.C + 1)

noncomputable def Bounds.bankFactor (b : Bounds) (m : ℕ) : ℝ :=
  6 * b.bankWindow m / b.c + 4 * b.bankWindow m

noncomputable def bankException (m : ℕ) : ℝ := 8 * (m : ℝ) + 8

theorem Bounds.bankWindow_bounds (b : Bounds) (m : ℕ) :
    0 < b.bankWindow m ∧
    gramChangeConstant m b.c b.C + m ≤ b.bankWindow m ∧
    gramChangeConstant 1 b.c b.C + 1 ≤ b.bankWindow m := by
  have := b.upper
  unfold bankWindow gramChangeConstant
  exact ⟨by positivity, le_add_of_nonneg_right (by positivity),
    le_add_of_nonneg_left (by positivity)⟩

theorem Bounds.bankFactor_pos (b : Bounds) (m : ℕ) : 0 < b.bankFactor m := by
  have := b.lower
  have := (b.bankWindow_bounds m).1
  unfold bankFactor
  positivity

theorem BankRegime.cross_width (h : BankRegime M) (m : ℕ) :
    3 * (b.bankWindow m * log M.V⁻¹) ≤
      b.bankFactor m * M.regretRate * √(b.c ^ 2 * (((d : ℝ) + 1) / 2)) ∧
    4 * (b.bankWindow m * log M.V⁻¹) ≤
      b.bankFactor m * M.regretRate * ((d : ℝ) + 1) := by
  have hw := (b.bankWindow_bounds m).1
  have hc := b.lower
  have hr := h.rate_nonneg
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.outcomes
  have ht : √d ≤ 2 * √(((d : ℝ) + 1) / 2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hu : √d ≤ (d : ℝ) + 1 := (sqrt_le_self_iff.mpr (.inr hd)).trans
    (le_add_of_nonneg_right zero_le_one)
  unfold Bounds.bankFactor
  constructor
  · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
    calc
      _ ≤ 3 * (b.bankWindow m * (M.regretRate * (2 * √(((d : ℝ) + 1) / 2)))) := by
        gcongr
        exact h.width_rate.trans (mul_le_mul_of_nonneg_left ht hr)
      _ = (6 * b.bankWindow m / b.c) * M.regretRate * (b.c * √(((d : ℝ) + 1) / 2)) := by
        field_simp
        ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ 4 * (b.bankWindow m * (M.regretRate * ((d : ℝ) + 1))) := by
      gcongr
      exact h.width_rate.trans (mul_le_mul_of_nonneg_left hu hr)
    _ = (4 * b.bankWindow m) * M.regretRate * ((d : ℝ) + 1) := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

end TMO
