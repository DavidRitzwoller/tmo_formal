/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Decision.WeightedRMS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A lower bound on the gain from a quadratic penalty

Compare two centers and two nonnegative contributions to the
squared penalty. A bounded standardized deviation leaves a fixed
positive fraction of the scale after subtracting that deviation.
-/

@[expose] public section
open Real
open ELU
namespace TMO

noncomputable def penaltyGap (K c : ℝ) := √(K ^ 2 + c) - K

variable {K c S x : ℝ}

theorem penaltyGap_pos (hc : 0 < c) (K : ℝ) : 0 < penaltyGap K c :=
  sub_pos.mpr (lt_sqrt_of_sq_lt (lt_add_of_pos_right _ hc))

theorem penaltyGap_identity (hc : 0 < c) (K : ℝ) :
    penaltyGap K c ^ 2 + 2 * K * penaltyGap K c = c := by
  unfold penaltyGap
  nlinarith only [sq_sqrt (by positivity : 0 ≤ K ^ 2 + c)]

theorem penaltyGap_le (hc : 0 < c) (hS : 0 ≤ S) (hx : x ≤ K * S) :
    x + penaltyGap K c * S ≤ √(x ^ 2 + c * S ^ 2) := by
  have h₁ := congrArg (fun t ↦ t * S ^ 2) (penaltyGap_identity hc K)
  have h₂ := mul_le_mul_of_nonneg_right hx (mul_nonneg (penaltyGap_pos hc K).le hS)
  apply le_sqrt_of_sq_le
  nlinarith only [h₁,h₂]

end TMO
