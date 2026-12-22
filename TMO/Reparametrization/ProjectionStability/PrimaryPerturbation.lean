/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Reparametrization.ProjectionStability.PrimaryEvent
public import ELU.Algebra.Projections.ProjectionBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic estimates on the primary event

First compare the projected covariance to the centered covariance,
then include the centering error. Apply the three entry bounds of
a null pair to its scale and its correlation.
-/

@[expose] public section
open ELU Matrix Finset Real
open scoped Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {K : ℝ}

/-- Common coefficient for the projection and centering errors together. -/
noncomputable def Bounds.entryError (b : Bounds) (K : ℝ) : ℝ :=
  4 * (2 + b.C) * K ^ 2 + (2 * b.C + 1)

theorem Bounds.entryError_pos (b : Bounds) (K : ℝ) : 0 < b.entryError K := by
  have := b.upper
  unfold entryError
  positivity

/-- Bound the two fractions in `eq: projection stability exact perturbation`
on the event for the affected coordinates. -/
theorem Model.projected_change (hl : 1 ≤ log M.V⁻¹) (x : Fin n → ℝ)
    (hN : (n : ℝ) / 4 ≤ ∑ j, x j ^ 2) {i k : Fin n}
    (hi : M.coordGood K x i) (hk : M.coordGood K x k) :
    |M.projectedCov x i k - M.centeredCov i k| ≤
      4 * (2 + b.C) * K ^ 2 * (M.V * log M.V⁻¹) := by
  have hn := M.n_pos
  have hC := (mul_pos b.upper M.unitScale_pos).le
  have ht := residual_congruence_bound M.centered_psd.1 M.centered_row_sum
    (by positivity : 0 < (n : ℝ) / 4) hN hC (M.centered_upper x) hi.1 hk.1 hi.2 hk.2
  refine ht.trans_eq ?_
  field_simp
  ring_nf
  rw [Real.sq_sqrt (zero_le_one.trans hl)]
  ring

/-- Combining projection and centering gives a common entry error for all
four entries of the selected two-dimensional block. -/
theorem Model.entry_change (hl : 1 ≤ log M.V⁻¹) (x : Fin n → ℝ)
    (hN : (n : ℝ) / 4 ≤ ∑ j, x j ^ 2) {i k : Fin n}
    (hi : M.coordGood K x i) (hk : M.coordGood K x k) :
    |M.projectedCov x i k - M.units.mat i k| ≤
      b.entryError K * (M.V * log M.V⁻¹) := by
  have hc := M.centered_error i k
  have hf : (2 * b.C + 1) * M.V ≤ (2 * b.C + 1) * (M.V * log M.V⁻¹) := by
    have := b.upper
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right M.target_pos.le hl) (by positivity)
  rw [Bounds.entryError, add_mul]
  exact (abs_sub_le _ (M.centeredCov i k) _).trans
    (add_le_add (M.projected_change hl x hN hi hk) (hc.trans hf))

/-- On a null pair, the two diagonal errors are relative to one and the
off-diagonal error is relative to zero. -/
theorem Model.primaryGood_parameters (hl : 1 ≤ log M.V⁻¹)
    (hd : b.entryError K * (M.V * log M.V⁻¹) ≤ 1 / 2)
    {i k : Fin n} (hnull : M.units.mat i k = 0) {x : Fin n → ℝ}
    (hg : M.primaryGood K i k x) :
    |ψ (M.projectedCov x) i k - 1| + |ρ (M.projectedCov x) i k| ≤
      (3 * b.entryError K) * (M.V * log M.V⁻¹) := by
  obtain ⟨hN, hi, hk⟩ := hg
  have ha := M.entry_change hl x hN hi hi
  have hb := M.entry_change hl x hN hk hk
  have hu := M.entry_change hl x hN hi hk
  rw [M.units.diagonal] at ha hb
  rw [hnull, sub_zero] at hu
  rw [mul_assoc]
  exact pair_parameters_close hd ha hb hu

end TMO
