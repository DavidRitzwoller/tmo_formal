/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Tails.ProjectedGramTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scaling a change of Gram entries by a lower variance bound
-/

@[expose] public section
open Matrix Real
open ELU
namespace TMO

variable {d : ℕ} {c C r v L T : ℝ}

theorem quadraticLevel_le (hd : 0 < d) (hl : 1 ≤ L) :
    quadraticLevel d L ≤ 2 * √d * L := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := Real.sqrt_le_self_iff.mpr (Or.inr hl)
  have h2 : 1 ≤ √d := by simpa using Real.sqrt_le_sqrt hd'
  rw [quadraticLevel, sqrt_mul (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h1 (sqrt_nonneg (d : ℝ)),
    le_mul_of_one_le_left (zero_le_one.trans hl) h2]

/-- Multiplier on the local covariance change. -/
noncomputable def gramMultiplier (d : ℕ) (c C v L : ℝ) :=
  768 * C / √(c ^ 2 * (c / 2)) * (√d + L / √v)

theorem gramWidth_pos (hd : 0 < d) (hc : 0 < C) (hr : 0 < r) (hl : 0 < L) :
    0 < gramWidth d C r L := by
  have := quadraticLevel_pos d hl
  unfold gramWidth
  positivity

theorem gramWidth_scaled (hd : 0 < d) (hc : 0 < c) (hC : 0 < C) (hl : 1 ≤ L)
    (hv : 0 < v) (hr : v ≤ r) (ht : d * c ≤ T) :
    3 * gramWidth d C r L ≤ gramMultiplier d c C v L * r * √(c ^ 2 * (T / 2)) := by
  have hp := hv.trans_le hr
  have hL := zero_lt_one.trans_le hl
  have hx : √r ≤ r / √v := by
    rw [le_div_iff₀ (sqrt_pos.mpr hv)]
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hr) (sqrt_nonneg _)).trans_eq
      (mul_self_sqrt hp.le)
  have h1 := mul_le_mul hx (quadraticLevel_le hd hl) (quadraticLevel_pos d hL).le (by positivity)
  have h2 : √d * √(c ^ 2 * (c / 2)) ≤ √(c ^ 2 * (T / 2)) := by
    rw [← sqrt_mul (by positivity)]
    exact sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg c)])
  have hg : 0 ≤ gramMultiplier d c C v L * r := by unfold gramMultiplier; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hg)
  have he : gramMultiplier d c C v L * r * (√d * √(c ^ 2 * (c / 2))) =
      768 * C * (d * r + (r / √v) * √d * L) := by
    unfold gramMultiplier
    field_simp
    ring_nf
    rw [sq_sqrt (by positivity), mul_comm (d : ℝ) (√v)]
  rw [he, gramWidth]
  linarith only [mul_le_mul_of_nonneg_left h1 hC.le,
    show 0 ≤ (d : ℝ) * C * r by positivity]

end TMO
