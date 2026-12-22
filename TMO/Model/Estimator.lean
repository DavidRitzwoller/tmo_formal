/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Residualization
public import Mathlib.Data.Fin.SuccPred
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The simplified estimator in Section 4

The first index of the data selects the outcome. For any primary outcome,
`succAbove` enumerates the remaining outcomes once each. At a constant primary
outcome the fitted component is zero for every minimizing slope.
-/

@[expose] public section
open ELU Finset
namespace TMO

variable {n d : ℕ}

/-- Each column is one outcome observed on all units. -/
abbrev Data (n d : ℕ) := Fin (d + 1) → Fin n → ℝ

/-- Empirical covariance of the unnormalized auxiliary residuals, after projection
on the centered primary column. For primary outcome zero this is the statistic
in the display labeled `eq: baseline auxiliary covariance statistic`. -/
noncomputable def screening (Y : Data n d) (j : Fin (d + 1)) (i i' : Fin n) : ℝ :=
  sampleMean fun k : Fin d ↦
    residualize (Y (j.succAbove k)) (Y j) i * residualize (Y (j.succAbove k)) (Y j) i'

/-- Simplified TMO with any designated primary outcome, as used in Section 5.
The weak inequality applies to all ordered pairs, including the diagonal. -/
noncomputable def estimate (Y : Data n d) (j : Fin (d + 1)) (δ : ℝ) : ℝ :=
  (∑ i, ∑ i', if δ ≤ |screening Y j i i'| then
    center (Y j) i * center (Y j) i' else 0) / (n : ℝ) ^ 2

/-- The off-diagonal pair is screened symmetrically. -/
theorem screening_comm (Y : Data n d) (j : Fin (d + 1)) (i i' : Fin n) :
    screening Y j i i' = screening Y j i' i := by
  simp only [screening, mul_comm]

/-- Retaining every pair yields zero by exact empirical centering. -/
theorem estimate_zero (Y : Data n d) (j : Fin (d + 1)) :
    estimate Y j 0 = 0 := by
  simp only [estimate, abs_nonneg, ite_true, ← mul_sum, sum_center, mul_zero, sum_const_zero,
    zero_div]

/-- A separate shift of each outcome leaves all screening statistics unchanged. -/
theorem screening_shift (hn : 0 < n) (Y : Data n d) (a : Fin (d + 1) → ℝ)
    (j : Fin (d + 1)) (i i' : Fin n) :
    screening (fun k l ↦ Y k l + a k) j i i' = screening Y j i i' := by
  simp only [screening, residualize, center_add_const hn]

/-- Each estimate is invariant to separate common means of the outcome columns. -/
theorem estimate_shift (hn : 0 < n) (Y : Data n d) (a : Fin (d + 1) → ℝ)
    (j : Fin (d + 1)) (δ : ℝ) :
    estimate (fun k l ↦ Y k l + a k) j δ = estimate Y j δ := by
  simp only [estimate, screening_shift hn Y a, center_add_const hn]

end TMO
