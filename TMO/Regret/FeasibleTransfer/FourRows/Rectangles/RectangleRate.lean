/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common summable bound for the errors of a covariance rectangle
-/

@[expose] public section
namespace TMO

/-- The two first-order constants bound the noise and the margin changes.
The other three constants control the quadratic, cross and interaction errors. -/
def rectangleRateConstant (B L M C I : ℝ) : ℝ :=
  96 * M * B ^ 2 + 128 * C * B + 8 * L + 192 * I

theorem rectangleRateConstant_nonneg {B L M C I : ℝ} (hb : 0 ≤ B) (hl : 0 ≤ L)
    (hm : 0 ≤ M) (hc : 0 ≤ C) (hi : 0 ≤ I) : 0 ≤ rectangleRateConstant B L M C I := by
  unfold rectangleRateConstant
  positivity

theorem rectangleRate_bound {B L M C I D q m i e u v : ℝ}
    (hb : 0 ≤ B) (hl : 0 ≤ L) (hM : 0 ≤ M) (hc : 0 ≤ C) (hI : 0 ≤ I)
    (hd : 1 ≤ D) (hq : 0 ≤ q) (hq' : q ≤ 4) (hm : 0 ≤ m) (hi : 0 ≤ i)
    (he : 0 ≤ e) (he' : e ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ B * D * e)
    (hv : v ≤ L * D * m) :
    3 * (M * (q + 4 * e) ^ 2 * u ^ 2) +
      2 * (2 * C * (q + 4 * e) * (8 * e) * u) +
      2 * (v * (q + 4 * e) * e + I * (8 * e) * (i + 6 * q * e + 12 * e ^ 2)) ≤
    rectangleRateConstant B L M C I * D ^ 2 * ((q + e) * (m + e) + i) * e := by
  let z := (q + e) * (m + e) + i
  have hz : 0 ≤ z := by unfold z; positivity
  have h1 : D ≤ D ^ 2 := by nlinarith
  have h2 : 1 ≤ D ^ 2 := hd.trans h1
  have h3 : q + 4 * e ≤ 8 := by linarith
  have h4 : q + 4 * e ≤ 4 * (q + e) := by linarith
  have h5 : (q + e) * e ≤ z := by unfold z; nlinarith
  have h6 : (q + e) * m ≤ z := by unfold z; nlinarith
  have h7 : i + 6 * q * e + 12 * e ^ 2 ≤ 12 * z := by
    linarith [mul_nonneg hq he, h5, show i + (q + e) * e ≤ z by unfold z; nlinarith]
  have hD : 0 ≤ D := by linarith
  have hA : 3 * (M * (q + 4 * e) ^ 2 * u ^ 2) ≤ 96 * M * B ^ 2 * D ^ 2 * z * e := by
    calc
      _ ≤ 3 * (M * (8 * (4 * (q + e))) * (B * D * e) ^ 2) := by
        rw [sq (q + 4 * e)]
        gcongr
      _ = 96 * M * B ^ 2 * D ^ 2 * ((q + e) * e) * e := by ring
      _ ≤ _ := by gcongr
  have hB : 2 * (2 * C * (q + 4 * e) * (8 * e) * u) ≤ 128 * C * B * D ^ 2 * z * e := by
    calc
      _ ≤ 2 * (2 * C * (4 * (q + e)) * (8 * e) * (B * D * e)) := by gcongr
      _ = 128 * C * B * D * ((q + e) * e) * e := by ring
      _ ≤ _ := by gcongr
  have hC : 2 * (v * (q + 4 * e) * e) ≤ 8 * L * D ^ 2 * z * e := by
    calc
      _ ≤ 2 * (L * D * m * (4 * (q + e)) * e) := by gcongr
      _ = 8 * L * D * ((q + e) * m) * e := by ring
      _ ≤ _ := by gcongr
  have hE : 2 * (I * (8 * e) * (i + 6 * q * e + 12 * e ^ 2)) ≤ 192 * I * D ^ 2 * z * e := by
    calc
      _ ≤ 2 * (I * (8 * e) * (12 * z)) := by gcongr
      _ = 192 * I * 1 * z * e := by ring
      _ ≤ _ := by gcongr
  change _ ≤ rectangleRateConstant B L M C I * D ^ 2 * z * e
  unfold rectangleRateConstant
  linarith only [hA, hB, hC, hE]

end TMO
