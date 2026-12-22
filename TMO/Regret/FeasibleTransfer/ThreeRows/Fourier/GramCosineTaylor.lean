/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.GramPairCosine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expansion of the joint cosine transform
-/

@[expose] public section
open Matrix Real
open ELU
namespace TMO

variable {B S T : Matrix (Fin 4) (Fin 4) ℝ} {d : ℕ} {w : Fin d → ℝ} {r e c C : ℝ}

/-- Real part of the average over the two signs of the second frequency. -/
noncomputable def gramCosineSlope (w : Fin d → ℝ) (B : Matrix (Fin 4) (Fin 4) ℝ) (u v : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • Complex.reLm.comp
    (arrayLinear (gramPairSymbol w u v) B + arrayLinear (gramPairSymbol w u (-v)) B)

theorem gramCosineSlope_apply (w : Fin d → ℝ) (B H : Matrix (Fin 4) (Fin 4) ℝ) (u v : ℝ) :
    gramCosineSlope w B u v H =
      ((arrayLinear (gramPairSymbol w u v) B H).re +
        (arrayLinear (gramPairSymbol w u (-v)) B H).re) / 2 := by
  rw [gramCosineSlope, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
    smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  rfl

theorem abs_average_re {z y : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (hy : ‖y‖ ≤ R) :
    |(z.re + y.re) / 2| ≤ R := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add ((Complex.abs_re_le_norm _).trans hz) ((Complex.abs_re_le_norm _).trans hy)))
    (by norm_num)).trans_eq (by ring)

theorem gramCosine_taylor (hb : GramReference B) (hd : 128 ≤ d)
    (hc : 0 < c) (hC : 0 < C) (hw : ∀ j, c ≤ w j) (hw' : ∀ j, |w j| ≤ C)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 16) (hs : InCovBall B r S) (ht : InCovBall B r T)
    (he : 0 ≤ e) (hh : ∀ i j, |T i j - S i j| ≤ e) (u v : ℝ) :
    |gramCosine w T u v - gramCosine w S u v - gramCosineSlope w B u v (T - S)| ≤
      gramPairConstant c C * d * r * e * (1 + u ^ 2)⁻¹ * (1 + v ^ 2)⁻¹ := by
  have h := gramPair_taylor hb hd hc hC hw hw' hr hr' hs ht he hh u
  have hn := h (-v)
  simp only [neg_sq] at hn
  refine le_trans (le_of_eq ?_) (abs_average_re (h v) hn)
  simp only [Complex.sub_re, gramCosine, gramCosineSlope_apply]
  congr 1
  ring

theorem gramDenominator_integrable_bound (hc : 0 < c) (u v : ℝ) :
    1 / gramDenominator c u v ^ 16 ≤
      gramFrequencyScale c ^ 2 * (1 + u ^ 2)⁻¹ * (1 + v ^ 2)⁻¹ := by
  have hd := gramDenominator_one c u v
  have hD := zero_lt_one.trans_le hd
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact (gramDenominator_prod hc u v).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by decide)) (sq_nonneg _))

theorem gramCosine_decay (hb : GramReference B) (hd : 128 ≤ d)
    (hc : 0 < c) (hw : ∀ j, c ≤ w j) (hr : r ≤ 1 / 16)
    (hs : InCovBall B r S) (u v : ℝ) :
    |gramCosine w S u v| ≤ gramFrequencyScale c ^ 2 * (1 + u ^ 2)⁻¹ * (1 + v ^ 2)⁻¹ := by
  have h := gramPairSymbol_decay hd (hb.geometry hr hs).2 hs.1 hc hw u
  have hn := h (-v)
  rw [show gramDenominator c u (-v) = gramDenominator c u v by
    simp only [gramDenominator, neg_sq]] at hn
  exact (abs_average_re (h v) hn).trans (gramDenominator_integrable_bound hc u v)

end TMO
