/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalMean.MeanScaleExpansion
public import TMO.Bias.Residualization.StrongSelection
public import ELU.Algebra.Matrices.CovarianceEntries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonal and off-diagonal comparisons for the conditional mean

Separate the diagonal, whose product is a square, before using a
lower bound on the distance of a correlation from one in absolute value.
-/

@[expose] public section
open MeasureTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {B : ℝ} (M : Model b n d s)

/-- `eq: conditional mean off diagonal correlation gap`. -/
theorem Model.off_diagonal_gap {i j : Fin n} (hij : i ≠ j) :
    b.c ≤ 1 - |M.units.mat i j| := by
  have he := covariance_abs_le_of_lower M.units.psd.1 M.units.lower hij
  rw [M.units.diagonal, M.units.diagonal] at he
  linarith

/-- `eq: conditional mean off diagonal probability comparison` and
the bound by one outside the parameter rectangle. -/
theorem Model.off_diagonal_change (h : VarianceRegime M) {i j : Fin n} (hij : i ≠ j)
    (δ : ℝ) (Y : Data n d) :
    |M.populationChange i j δ Y| ≤ 128 / b.c * √d * (M.D + M.R i j Y) := by
  have hc := b.lower
  have hd := M.D_pos
  have hh := M.off_diagonal_gap hij
  by_cases hr : M.R i j Y ≤ b.c / 8
  · have hs := M.feasible_scale_close i j Y
      (by linarith [abs_nonneg (M.units.mat i j), h.gap])
    have he := M.projected_error i j Y
    have hu : b.c / 2 ≤ ψ (M.projectedCov (primary Y)) i j -
        |M.projectedCov (primary Y) i j| := by
      linarith only [h.gap, hr, hh, (abs_le.mp hs).1, he,
        abs_sub_abs_le_abs_sub (M.projectedCov (primary Y) i j) (M.units.mat i j)]
    have ht := gaussianGramTail_change M.θ δ h.outcomes (by positivity : 0 < b.c / 2)
      (by linarith : b.c / 2 ≤ 1 - |M.units.mat i j|) hu (add_le_add hs he)
    rw [div_one] at ht
    exact ht.trans_eq (by field_simp; ring)
  have hu := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ d by exact_mod_cast h.outcomes)
  refine (M.abs_populationChange i j δ Y).trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc, one_mul, mul_assoc]
  have ht := le_mul_of_one_le_left (add_nonneg hd.le (M.R_nonneg i j Y)) hu
  linarith

/-- The two Gaussian approximations on the diagonal use the same
auxiliary eigenvalues and strictly positive marginal variances. -/
theorem Model.diagonal_change (hB : BerryEsseen.{0} B) (hb : 0 ≤ B)
    (h : VarianceRegime M) (i : Fin n) (δ : ℝ) (Y : Data n d) :
    |M.populationChange i i δ Y| ≤
      256 * B * ((b.C / b.c) / √d) + 36 * √d * (M.D + M.R i i Y) := by
  have hd := M.D_pos
  by_cases hr : M.R i i Y ≤ 1 / 8
  · obtain ⟨G,hg,-,-⟩ := M.projected_representation (primary Y)
    obtain ⟨G',hh,-,-⟩ := M.population_regression.1.weighted_gram M.aux_posDef
    have hu := M.projected_error i i Y
    have hi : M.projectedCov (primary Y) i i ∈ Set.Icc (1 / 2 : ℝ) 2 := by
      rw [M.units.diagonal] at hu
      constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2, h.centering]
    have hk : M.units.mat i i ∈ Set.Icc (1 / 2 : ℝ) 2 := by
      rw [M.units.diagonal]; constructor <;> norm_num
    have ht := hg.gramTail_change hh hB hb (M.θ_sq_pos h.outcomes) M.θ_normalized i i
      (M.projected_psd _) M.units.psd hi hi hk hk hu hu hu δ
    dsimp only at ht
    simp only [M.units.diagonal, mul_one, sqrt_one, div_one] at ht
    simpa only [populationChange, feasibleH, H, ρ, ψ, M.units.diagonal] using ht
  have hu := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ d by exact_mod_cast h.outcomes)
  have := b.lower
  have := b.upper
  refine (M.abs_populationChange i i δ Y).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [mul_assoc]
  linarith [le_mul_of_one_le_left (add_nonneg hd.le (M.R_nonneg i i Y)) hu]

end TMO
