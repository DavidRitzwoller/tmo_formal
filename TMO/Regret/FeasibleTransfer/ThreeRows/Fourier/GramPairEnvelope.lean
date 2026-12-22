/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.GramPairScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrable bound for the second-order remainder
-/

@[expose] public section
open Matrix Real
open ELU
namespace TMO

variable {d : ℕ} {c C : ℝ}

/-- Only the bounds on the weights enter this constant. -/
noncomputable def gramPairConstant (c C : ℝ) : ℝ :=
  let B := gramFrequencyScale c
  2 * (768 ^ 2 * (1 + 16 * (C * B)) ^ 8 * (C * B) ^ 2) * B ^ 2

theorem gramPairConstant_nonneg (c C : ℝ) : 0 ≤ gramPairConstant c C := by
  unfold gramPairConstant
  dsimp only
  positivity

theorem gramDenominator_prod (hc : 0 < c) (u v : ℝ) :
    (1 + u ^ 2) * (1 + v ^ 2) ≤ gramFrequencyScale c ^ 2 * gramDenominator c u v ^ 2 := by
  have h := gramFrequencyScale_lower hc u v
  rw [← mul_pow, sq (gramFrequencyScale c * _)]
  exact mul_le_mul (by linarith [sq_nonneg v]) (by linarith [sq_nonneg u])
    (by positivity) (by linarith [sq_nonneg u, sq_nonneg v])

theorem gramPair_envelope (hc : 0 < c) (hC : 0 < C) (u v : ℝ) :
    let F := gramFrequency C u v
    2 * (768 ^ 2 * (1 + 16 * F) ^ 8 * F ^ 2) * (1 / gramDenominator c u v ^ 16) ≤
      gramPairConstant c C * (1 + u ^ 2)⁻¹ * (1 + v ^ 2)⁻¹ := by
  let F := gramFrequency C u v
  let D := gramDenominator c u v
  let B := gramFrequencyScale c
  have hd : 1 ≤ D := gramDenominator_one c u v
  have hD : 0 < D := zero_lt_one.trans_le hd
  have hb : 0 < B := gramFrequencyScale_pos c
  have hf : 0 ≤ F := by unfold F gramFrequency; positivity
  have hu : F ≤ C * B * D := gramFrequency_le hc hC u v
  have hv : 1 + 16 * F ≤ (1 + 16 * (C * B)) * D := by linarith
  have hz : (1 + u ^ 2) * (1 + v ^ 2) ≤ B ^ 2 * D ^ 2 := gramDenominator_prod hc u v
  dsimp only
  rw [mul_one_div, mul_assoc (gramPairConstant c C), ← mul_inv, ← div_eq_mul_inv]
  change 2 * (768 ^ 2 * (1 + 16 * F) ^ 8 * F ^ 2) / D ^ 16 ≤ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 2 * (768 ^ 2 * ((1 + 16 * (C * B)) * D) ^ 8 * (C * B * D) ^ 2) *
        (B ^ 2 * D ^ 2) := by gcongr
    _ = gramPairConstant c C * D ^ 12 := by
      change _ = 2 * (768 ^ 2 * (1 + 16 * (C * B)) ^ 8 * (C * B) ^ 2) * B ^ 2 * D ^ 12
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by decide))
      (gramPairConstant_nonneg _ _)

end TMO
