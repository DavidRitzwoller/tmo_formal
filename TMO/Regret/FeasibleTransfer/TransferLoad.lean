/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.TransferClasses
public import TMO.Variance.ConditionalVariance.Clipping.BlockPerturbationMoments
public import ELU.Statistics.Regression.RemovedCovariance
public import ELU.Statistics.Regression.ResidualLoadMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Row bounds for the feasible and population screens

For the covariance inputs to the fixed-bank comparison, keep the
intercept in the removed component. The Gaussian regressor is centered.
The covariance multiplying its direction is the original unit matrix.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset ELU Real
open scoped ENNReal
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

noncomputable def Bounds.loadFactor (b : Bounds) := 1 + b.C ^ 2

theorem Bounds.loadFactor_one (b : Bounds) : 1 ≤ b.loadFactor :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem Model.row_total (i : Fin n) : ∑ j, |M.units.mat i j| ≤ b.C ^ 2 :=
  (M.row_bound i).trans ((mul_le_mul_of_nonneg_left M.n_mul_target_le b.upper.le).trans_eq
    (sq _).symm)

theorem Model.centered_row_form (i : Fin n) :
    M.units.mat i ⬝ᵥ (M.centeredCov *ᵥ M.units.mat i) ≤ b.C ^ 4 := by
  have hs : ∑ j, M.units.mat i j ^ 2 ≤ b.C ^ 2 := by
    refine le_trans (sum_le_sum fun j _ ↦ ?_) (M.row_total i)
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (M.units.abs_le i j)
  refine (le_abs_self _).trans ((M.centered_upper _).trans ?_)
  have := b.upper
  calc
    _ ≤ b.C * b.C * b.C ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left M.n_mul_target_le b.upper.le) hs
        (by positivity) (by positivity)
    _ = _ := by ring

/-- A common row bound for the intercept and the fitted component. -/
noncomputable def Model.rowLoad (i : Fin n) (Y : Data n d) :=
  2 * b.loadFactor * residualLoad M.units.mat (primary Y) i

theorem Model.target_le_load (i : Fin n) (Y : Data n d) : M.V ≤ M.rowLoad i Y := by
  have hu : b.C ≤ 2 * b.loadFactor := by
    unfold Bounds.loadFactor
    nlinarith [sq_nonneg (b.C - 1)]
  have hp : 1 / (n : ℝ) ≤ residualLoad M.units.mat (primary Y) i :=
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))
  exact M.target_bounds.2.trans (by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hu hp (by positivity) (b.upper.le.trans hu))

theorem Model.removal {r : ℝ} (i k : Fin n) (Y : Data n d)
    (hi : M.rowLoad i Y ≤ r) (hk : M.rowLoad k Y ≤ r) :
    RemovalBound M.units.mat (projection (primary Y)) i k r := by
  have hs (j : Fin n) : (∑ l, |M.units.mat j l|) ≤ b.loadFactor :=
    (M.row_total j).trans (le_add_of_nonneg_left zero_le_one)
  refine residual_removalBound M.units.psd
    (fun j ↦ (abs_sum_le_sum_abs _ _).trans (hs j)) b.loadFactor_one (fun v ↦ ?_) _ _ _ ?_
  · have hu := abs_quadratic_le_of_rows M.units.psd.1 hs v
    rw [← real_quadratic_apply, star_trivial] at hu
    exact (le_abs_self _).trans hu
  · unfold rowLoad at hi hk
    linarith

noncomputable def Bounds.loadConstant (b : Bounds) :=
  2 * b.loadFactor * ((1 + 8 * (b.C ^ 2 + b.C ^ 4) / b.c) / b.c)

theorem Bounds.loadConstant_pos (b : Bounds) : 0 < b.loadConstant := by
  have := b.lower
  unfold loadConstant loadFactor
  positivity

theorem Model.rowLoad_moments (i : Fin n) {m : ℕ} (hm : 0 < m) :
    AllMoments M.P (M.rowLoad i) ∧
      lpNorm (M.rowLoad i) (2 * m) M.P ≤ b.loadConstant * M.V * m := by
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast M.three_le
  have ht := centering_trace_of_pos (show 0 < n by exact_mod_cast M.n_pos)
  have hp : 0 < ∑ j, centeringMatrix n j j := ht.symm ▸ (by linarith : 0 < (n : ℝ) - 1)
  have hh := M.primary_vector.residualLoad_moment M.centered_psd
    (centering_transpose n) (centering_mul_self n) hp (centered_mul_centering M.units.mat)
    b.lower (centered_quadratic_lower M.units.lower) i (M.centered_diag_uniform i)
    (M.centered_row_form i) hm
  refine ⟨hh.1.const_mul _, ?_⟩
  have hD : 0 ≤ 2 * b.loadFactor := by linarith [b.loadFactor_one]
  change lpNorm ((2 * b.loadFactor) • (fun Y ↦ residualLoad M.units.mat (primary Y) i))
    (2 * m) M.P ≤ _
  rw [lpNorm_const_smul, coe_nnNorm, norm_eq_abs, abs_of_nonneg hD, Bounds.loadConstant,
    mul_assoc (2 * b.loadFactor), mul_assoc (2 * b.loadFactor)]
  refine mul_le_mul_of_nonneg_left (hh.2.trans ?_) hD
  rw [ht]
  have hv := M.inv_n_target
  have hv' : (1 : ℝ) / (n - 1 : ℝ) ≤ 2 * (M.V / b.c) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by norm_num))
    have hn' : 0 < (n : ℝ) - 1 := by linarith
    have := M.n_pos
    field_simp
    linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc := b.lower
  have h1 := hv.trans (le_mul_of_one_le_right (by have := M.target_pos; positivity) hm')
  have h2 := mul_le_mul_of_nonneg_left hv'
    (by positivity : 0 ≤ 4 * (b.C ^ 2 + b.C ^ 4) * m / b.c)
  convert add_le_add h1 h2 using 1 <;> ring

end TMO
