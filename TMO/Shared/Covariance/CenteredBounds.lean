/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.Covariance.AuxiliaryScales
public import ELU.Algebra.Matrices.CovarianceEntries
public import ELU.Algebra.Projections.CenteredCovariance
public import ELU.Algebra.Projections.SpectralCubic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centered unit covariance

The absolute row-sum assumption is used before empirical centering.
It controls both the change of each entry and the operator bound.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Matrix Finset Filter Real
open scoped Matrix Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} {T : Type*} (M : Model b n d s)

theorem Model.n_pos (M : Model b n d s) : (0 : ℝ) < n := by
  exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) M.three_le)

/-- The common scale for the absolute row sums and the operator bound. -/
theorem Model.row_bound (i : Fin n) : (∑ k, |M.units.mat i k|) ≤ b.C * (n * M.V) := by
  have h : (∑ k, |M.units.mat i k|) / n ≤ b.C * M.V := M.balance i
  exact ((div_le_iff₀ M.n_pos).mp h).trans_eq (by ring)

theorem Model.unitScale_pos : 0 < (n : ℝ) * M.V := mul_pos M.n_pos M.target_pos

/-- The entrywise centering error in `eq: basic centering deviation`. -/
theorem Model.centered_error (i k : Fin n) :
    |M.centeredCov i k - M.units.mat i k| ≤ (2 * b.C + 1) * M.V := by
  have he : |M.centeredCov i k - M.units.mat i k| ≤ 2 * (b.C * M.V) + |M.V| :=
    centered_entry_bound M.units.mat M.units.psd.1 M.balance i k
  rw [abs_of_pos M.target_pos] at he
  exact he.trans_eq (by ring)

/-- Orthogonal projection preserves positive semidefiniteness. -/
theorem Model.centered_psd : M.centeredCov.PosSemidef :=
  centering_posSemidef _ M.units.psd

/-- Each row of the centered covariance sums to zero. -/
theorem Model.centered_row_sum (i : Fin n) : ∑ k, M.centeredCov i k = 0 :=
  ELU.centered_row_sum M.units.mat i

/-- The bound on the operator norm of the centered matrix from the
absolute row sums of the original matrix. -/
theorem Model.centered_upper (x : Fin n → ℝ) :
    |x ⬝ᵥ (M.centeredCov *ᵥ x)| ≤ b.C * (n * M.V) * ∑ i, x i ^ 2 := by
  have hp : 0 ≤ x ⬝ᵥ (M.centeredCov *ᵥ x) := by
    simpa only [star_trivial] using M.centered_psd.dotProduct_mulVec_nonneg x
  rw [abs_of_nonneg hp]
  have he := centered_quadratic_le (A := M.units.mat) (mul_pos b.upper M.unitScale_pos).le
    (fun y ↦ (le_abs_self _).trans (abs_quadratic_le_of_rows M.units.psd.1 M.row_bound y)) x
  rw [← real_quadratic_apply] at he
  simpa only [star_trivial, Model.centeredCov] using he

/-- Uniform upper bound on the eigenvalues of the primary covariance. -/
theorem Model.centered_eigenvalue_le (i : Fin n) :
    M.centered_psd.1.eigenvalues i ≤ b.C * (n * M.V) :=
  centering_eigenvalue_le _ M.units.psd (mul_pos b.upper M.unitScale_pos).le M.row_bound i

/-- Exact trace in `eq: basic trace identity`. -/
theorem Model.centered_trace : (∑ i, M.centeredCov i i) = (n : ℝ) * (1 - M.V) := by
  have hn := M.n_pos
  unfold Model.centeredCov Model.V
  rw [ELU.centered_trace]
  simp only [M.units.diagonal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

/-- Diagonal bound used to control the coordinates of the centered
primary vector. -/
theorem Model.centered_diag_le (hv : (2 * b.C + 1) * M.V ≤ 1) (i : Fin n) :
    M.centeredCov i i ≤ 2 := by
  have he := (abs_le.mp (M.centered_error i i)).2
  rw [M.units.diagonal] at he
  linarith

/-- Unit diagonal and positive semidefiniteness bound every correlation. -/
theorem Correlation.abs_le (A : Correlation b n) (i k : Fin n) :
    |A.mat i k| ≤ 1 := by
  have h := covariance_abs_le_diagonal_avg A.psd i k
  rw [A.diagonal, A.diagonal] at h
  exact h.trans_eq (by norm_num)

/-- Away from the diagonal, uniform conditioning separates the correlations
from both endpoints. -/
theorem Correlation.abs_le_off (A : Correlation b n) {i k : Fin n} (hi : i ≠ k) :
    |A.mat i k| ≤ 1 - b.c := by
  have h := covariance_abs_le_of_lower A.psd.1 A.lower hi
  rw [A.diagonal, A.diagonal] at h
  exact h.trans_eq (by ring)

end TMO
