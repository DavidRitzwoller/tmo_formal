/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Reparametrization.ProjectionStability.PrimaryTails
public import TMO.Reparametrization.ProjectionStability.ProjectionEvent
import Mathlib.Tactic.Linarith

/-!
# The good event for a fixed pair of units

Use a single cutoff for each of the two entries of the primary vector
and of its image under the centered covariance. Control the exceptional
probability by a union bound, without assuming independence.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Matrix Real
open scoped Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {q : ℝ}

/-- Coordinate conditions in `eq: projection stability good event`. -/
def Model.coordGood (K : ℝ) (x : Fin n → ℝ) (i : Fin n) : Prop :=
  |x i| ≤ K * √(log M.V⁻¹) ∧
  |(M.centeredCov *ᵥ x) i| ≤ K * (n * M.V) * √(log M.V⁻¹)

/-- The event controlling both linear and quadratic terms of the
projection perturbation. -/
def Model.primaryGood (K : ℝ) (i k : Fin n) (x : Fin n → ℝ) : Prop :=
  (n : ℝ) / 4 ≤ (∑ j, x j ^ 2) ∧ M.coordGood K x i ∧ M.coordGood K x k

/-- A fixed coordinate and its covariance image exceed their cutoffs
with probability at most four times the higher power of the baseline. -/
theorem Model.coord_failure (hv : M.V ≤ 1 / 2) (hc : (2 * b.C + 1) * M.V ≤ 1)
    (hq : 0 < q) (i : Fin n) :
    M.P.real {Y | ¬M.coordGood (b.cutoff q) (primary Y) i} ≤ 4 * M.V ^ (q + 1) := by
  have hv' : M.V ≤ 1 := by linarith
  have hq' : 0 < q + 1 := by positivity
  have ht := gaussian_abs_log_threshold ((M.centered_array.joint.eval 0).eval i)
    (M.centered_array.mean 0 i) b.coordBound_pos (w := 1) zero_lt_one M.target_pos hv' hq'
    (by simpa only [primary, one_pow, mul_one] using M.primary_var_le hc i)
  have hu := gaussian_abs_log_threshold ((M.weighted_primary_array.joint.eval 0).eval i)
    (M.weighted_primary_array.mean 0 i) b.coordBound_pos M.unitScale_pos M.target_pos hv' hq'
    (M.weighted_primary_var_le hc i)
  rw [mul_one] at ht
  rw [show 4 * M.V ^ (q + 1) = 2 * M.V ^ (q + 1) + 2 * M.V ^ (q + 1) by ring]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add ht hu))
  intro Y hy
  exact or_iff_not_imp_left.mpr fun ht' ↦ (le_of_not_ge fun hu' ↦
    hy ⟨le_of_not_ge ht', hu'⟩)

/-- The uniform probability estimate in `eq: projection stability good event probability`. -/
theorem Model.primary_failure (hv : M.V ≤ 1 / 2) (hc : (2 * b.C + 1) * M.V ≤ 1)
    (hq : 0 < q) (i k : Fin n) :
    M.P.real {Y | ¬M.primaryGood (b.cutoff q) i k (primary Y)} ≤
      exp (-(1 / (32 * b.C)) / M.V) + 8 * M.V ^ (q + 1) := by
  have hh := add_le_add (M.coord_failure hv hc hq i) (M.coord_failure hv hc hq k)
  have ht := add_le_add (M.primary_norm_tail hv) ((measureReal_union_le _ _).trans hh)
  rw [show 8 * M.V ^ (q + 1) = 4 * M.V ^ (q + 1) + 4 * M.V ^ (q + 1) by ring]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans ht)
  intro Y hy
  by_cases h : (∑ j, primary Y j ^ 2) ≤ (n : ℝ) / 4
  · exact Or.inl h
  · exact Or.inr (not_and_or.mp fun he ↦ hy ⟨le_of_not_ge h, he⟩)

end TMO
