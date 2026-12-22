/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.OracleBank.ContrastProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conversion from projected screen energy to the oracle standard deviation
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Filter Real
namespace TMO
variable {b : Bounds} {n d s : ℕ} {M : Model b n d s} {δ : ℝ}

noncomputable def Bounds.scaleFactor (b : Bounds) : ℝ := 2 * b.C / b.c

theorem Bounds.scaleFactor_pos (b : Bounds) : 0 < b.scaleFactor :=
  div_pos (mul_pos (by norm_num) b.upper) b.lower

/-- Keep the n⁻² normalization of the quadratic form when converting
the count estimate to a lower bound for the realized standard deviation. -/
theorem BankRegime.frequent_scale (h : BankRegime M) (Y : Data n d)
    (he : b.c ^ 2 * (n : ℝ) ^ 2 * M.H δ 1 0 ≤
      2 * quadraticVariance (M.blockMask δ (singletonBlock 0) Y) M.centeredCov) :
    M.V * √(M.H δ 1 0) ≤ b.scaleFactor * M.bankScale δ Y := by
  have hn := M.n_pos
  have hc := b.lower
  have hv := M.target_pos
  have hp := (M.H_range δ 1 0).1
  have hs := M.bankScale_nonneg δ Y
  have ht : b.c * √(M.H δ 1 0) ≤ 2 * n * M.bankScale δ Y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt hp, mul_pow, M.bankScale_sq h.outcomes,
      Model.blockWeight, quadraticVariance_scale]
    field_simp
    linarith only [he, mul_nonneg (mul_nonneg (sq_nonneg b.c)
      (sq_nonneg (n : ℝ))) hp]
  rw [Bounds.scaleFactor, div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_left ht hv.le,
    mul_le_mul_of_nonneg_right M.n_mul_target_le hs]

theorem BankRegime.scale_dichotomy (h : BankRegime M) (Y : Data n d) {K : ℝ} (hk : 0 ≤ K)
    (he : M.H δ 1 0 ≤ K * M.regretRate ^ 2 ∨
      b.c ^ 2 * (n : ℝ) ^ 2 * M.H δ 1 0 ≤
        2 * quadraticVariance (M.blockMask δ (singletonBlock 0) Y) M.centeredCov) :
    M.V * √(M.H δ 1 0) ≤ b.scaleFactor * M.bankScale δ Y +
      √K * (M.V * M.regretRate) := by
  have hv := M.target_pos
  have hr := h.rate_nonneg
  rcases he with hl | hu
  · apply le_add_of_nonneg_of_le (mul_nonneg b.scaleFactor_pos.le (M.bankScale_nonneg δ Y))
    have hh := sqrt_le_sqrt hl
    rw [sqrt_mul hk, sqrt_sq hr] at hh
    exact (mul_le_mul_of_nonneg_left hh hv.le).trans_eq (mul_left_comm _ _ _)
  · exact le_add_of_le_of_nonneg (h.frequent_scale Y hu) (by positivity)

end TMO
