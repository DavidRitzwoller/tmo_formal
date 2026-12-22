/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.Calibration.PenaltyGap
public import ELU.Statistics.Decision.WeightedRMS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Score coercivity for a weighted contrast penalty

Center the anchor at a reference and compare the empirical spread
to an independent scale bound. A transfer estimate for the centered
error and the penalty preserves the positive scale coefficient.
-/

@[expose] public section
open Real Finset
open ELU
namespace TMO

variable {m : ℕ} {q : Fin m → ℝ} {a t u c S K e : ℝ}

theorem weightedRMS_anchor (hm : 0 < m) (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (x : Fin m → ℝ) (a t c S : ℝ) :
    √((a - t) ^ 2 + c * S ^ 2) ≤
      weightedRMS q (fun i ↦ x i - a) + |t - sampleMean x| +
        √(max 0 (c * S ^ 2 - sampleMean (fun i ↦ center x i ^ 2))) := by
  have hb : 0 ≤ sampleMean (fun i ↦ center x i ^ 2) :=
    div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have h := sqrt_sq_add_transfer (a - t) (a - sampleMean x) (c * S ^ 2) _ hb
  rw [sub_sub_sub_cancel_left, abs_sub_comm (sampleMean x) t] at h
  exact h.trans (add_le_add_left (add_le_add_left (weightedRMS_lower hm hq x a) _) _)

theorem weightedRMS_coercive (hm : 0 < m) (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (x : Fin m → ℝ) (hc : 0 < c) (hS : 0 ≤ S) (hx : |a - t| ≤ K * S)
    (he : |t - sampleMean x| + √(max 0 (c * S ^ 2 - sampleMean (fun i ↦ center x i ^ 2))) +
        |t - u| ≤ penaltyGap K c / 2 * S + e) :
    penaltyGap K c / 2 * S - e ≤ u - (a - weightedRMS q (fun i ↦ x i - a)) := by
  have hl := (penaltyGap_le hc hS ((le_abs_self _).trans hx)).trans
    (weightedRMS_anchor hm hq x a t c S)
  linarith only [he, hl, le_abs_self (t - u)]

/-- Transfer the lower score bound by controlling the centered
difference of the two estimates and the difference of the penalties. -/
theorem score_lower_transfer {b v p q L E : ℝ} (h : L ≤ u - (a - p))
    (he : |b - a - (v - u)| + |q - p| ≤ E) :
    L - E ≤ v - (b - q) := by
  linarith only [h, he, le_abs_self (b - a - (v - u)), neg_le_abs (q - p)]

theorem score_upper_transfer {b v p q A E : ℝ} (h : |a - u| + p ≤ A)
    (he : |b - a - (v - u)| + |q - p| ≤ E) :
    v - (b - q) ≤ A + E := by
  linarith only [h, he, neg_le_abs (a - u), neg_le_abs (b - a - (v - u)), le_abs_self (q - p)]

end TMO
