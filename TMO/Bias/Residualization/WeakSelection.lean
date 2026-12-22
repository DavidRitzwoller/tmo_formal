/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.Residualization.ScreeningPerturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Screening changes on weak spatial pairs

Take the cutoff in `eq: feasible weak strong pairs` to be one eighth.
On the small perturbation event both rotated variances exceed one
quarter. On its complement use the unit bound on probability changes.
-/

@[expose] public section
open MeasureTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

theorem Model.weak_oracle_interior (hv : M.D ≤ 1 / 8) (i k : Fin n)
    (hw : |M.units.mat i k| ≤ 1 / 8) :
    1 / 4 ≤ ψ M.centeredCov i k - |M.centeredCov i k| := by
  have hs := M.oracle_scale_close (show M.D ≤ 1 / 2 by linarith) i k
  have hc : |M.centeredCov i k| ≤ M.D + |M.units.mat i k| := by
    linarith only [abs_sub_abs_le_abs_sub (M.centeredCov i k) (M.units.mat i k),
      show |M.centeredCov i k - M.units.mat i k| ≤ M.D from M.centered_error i k]
  linarith [(abs_le.mp hs).1]

theorem Model.weak_projected_interior (hv : M.D ≤ 1 / 8) (i k : Fin n)
    (hw : |M.units.mat i k| ≤ 1 / 8) (Y : Data n d) (hr : M.R i k Y ≤ 1 / 8) :
    1 / 4 ≤ ψ (M.projectedCov (primary Y)) i k - |M.projectedCov (primary Y) i k| := by
  have hs := M.feasible_scale_close i k Y (by linarith)
  have hc : |M.projectedCov (primary Y) i k| ≤ M.D + M.R i k Y + |M.units.mat i k| := by
    linarith only [abs_sub_abs_le_abs_sub (M.projectedCov (primary Y) i k)
      (M.units.mat i k), M.projected_error i k Y]
  linarith [(abs_le.mp hs).1]

theorem Model.weak_change_H (hd : 1 ≤ d) (hv : M.D ≤ 1 / 8) (i k : Fin n)
    (hw : |M.units.mat i k| ≤ 1 / 8) (δ : ℝ) (Y : Data n d) :
    |M.ΔH i k δ Y| ≤ 768 * √d * M.R i k Y := by
  by_cases hr : M.R i k Y ≤ 1 / 8
  · have hl : |M.Δψ i k Y| + |M.entryChange i k Y| ≤ 6 * M.R i k Y := by
      linarith only [M.scale_change (by linarith) i k Y (by linarith), (M.R_bounds i k Y).2.2]
    exact (gaussianGramTail_change M.θ δ hd (by norm_num : (0 : ℝ) < 1 / 4)
      (M.weak_oracle_interior hv i k hw) (M.weak_projected_interior hv i k hw Y hr)
      hl).trans_eq (by ring)
  have hs := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ d by exact_mod_cast hd)
  exact (M.abs_change_H i k δ Y).trans (by
    nlinarith [le_mul_of_one_le_left (M.R_nonneg i k Y) hs])

/-- The first projection moment controls the weighted probability change. -/
theorem Model.weak_selection (hd : 1 ≤ d) (hv : M.D ≤ 1 / 8) (i k : Fin n)
    (hw : |M.units.mat i k| ≤ 1 / 8) (δ : ℝ) :
    (∫ Y, |primaryProduct i k Y| * |M.ΔH i k δ Y| ∂M.P) ≤
      768 * b.firstR * (M.V * √d) := by
  have he := weighted_remainder_le (M.allMoments_primaryProduct i k) (M.allMoments_R i k)
    (X := M.ΔH i k δ) (a := 768 * √d) (b := 0)
    (fun Y ↦ by simpa using M.weak_change_H hd hv i k hw δ Y)
  rw [zero_mul, add_zero] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (M.weighted_R_one i k)
    (by positivity : 0 ≤ 768 * √d)).trans_eq (by ring))

end TMO
