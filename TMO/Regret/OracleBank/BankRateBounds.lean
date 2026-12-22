/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.OracleBank.BankRegime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consequences of the three summands of the regret rate
-/

@[expose] public section
open Real
namespace TMO
variable {b : Bounds} {n d s : ℕ} {M : Model b n d s}

theorem BankRegime.rate_nonneg (h : BankRegime M) : 0 ≤ M.regretRate :=
  (M.regret_controls h.log).1

theorem BankRegime.target_sq (h : BankRegime M) : M.V ≤ M.regretRate ^ 2 := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.outcomes
  exact ((le_mul_of_one_le_left M.target_pos.le hd).trans
    (le_mul_of_one_le_right (mul_nonneg (by positivity) M.target_pos.le)
      (one_le_pow₀ h.log))).trans (M.regret_controls h.log).2.1

theorem BankRegime.target_rate (h : BankRegime M) : M.V ≤ M.regretRate :=
  h.target_sq.trans (by nlinarith [h.rate_nonneg,h.rate])

theorem BankRegime.support_rate (h : BankRegime M) :
    ((s : ℝ) + 1) / n ≤ 2 * M.regretRate ^ 2 := by
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast M.sparsity_pos
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.outcomes
  have ht := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ s) (Real.one_le_sqrt.mpr hd)
  have he : (s : ℝ) + 1 ≤ 2 * (s * √d) := by linarith
  refine (div_le_div_of_nonneg_right he M.n_pos.le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (M.regret_controls h.log).2.2.2 (by norm_num)

theorem BankRegime.width_rate (h : BankRegime M) :
    log M.V⁻¹ ≤ M.regretRate * √d := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.outcomes
  exact (div_le_iff₀ (sqrt_pos.mpr (zero_lt_one.trans_le hd))).mp
    (M.regret_controls h.log).2.2.1

end TMO
