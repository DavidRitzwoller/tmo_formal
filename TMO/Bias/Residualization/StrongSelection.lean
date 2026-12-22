/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.Residualization.CorrectionRegime
public import TMO.Bias.Residualization.WeakSelection
public import ELU.Probability.Gaussian.GramMatrices.Comparison.GramNormalChange
public import ELU.Algebra.FiniteSums.WeightedAffineBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong pairs and the diagonal

Use the two normal approximations in `eq: feasible strong gaussian decomposition`.
A pair may be perfectly correlated, so the comparison uses the variance
of the product and only lower bounds the two marginal variances.
-/

@[expose] public section
open MeasureTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {B : ℝ} (M : Model b n d s)

/-- Coefficient of the two Berry–Esseen errors after weighting. -/
noncomputable def Bounds.strongConstant (b : Bounds) (B : ℝ) : ℝ :=
  256 * B * (b.C / b.c) * (√3 * b.C ^ 2)

theorem Bounds.strongConstant_nonneg (b : Bounds) (hb : 0 ≤ B) : 0 ≤ b.strongConstant B := by
  have := b.lower
  have := b.upper
  unfold strongConstant
  positivity

theorem Model.strong_change_H (hB : BerryEsseen.{0} B) (hb : 0 ≤ B)
    (h : CorrectionRegime M) (i k : Fin n) (δ : ℝ) (Y : Data n d) :
    |M.ΔH i k δ Y| ≤ 256 * B * ((b.C / b.c) / √d) + 36 * √d * M.R i k Y := by
  by_cases hr : M.R i k Y ≤ 1 / 8
  · obtain ⟨G, hg, -, -⟩ := M.projected_representation (primary Y)
    obtain ⟨H, hh, -, -⟩ := M.oracle_representation
    obtain ⟨hi,hk⟩ := M.projected_diagonal i k Y
    have hp {x : ℝ} (hx : |x - 1| ≤ M.D + M.R i k Y) :
        x ∈ Set.Icc (1 / 2 : ℝ) 2 := by
      obtain ⟨h1,h2⟩ := abs_le.mp hx
      constructor <;> linarith [h.centering]
    obtain ⟨hu,hv,hw⟩ := M.R_bounds i k Y
    exact hg.gramTail_change hh hB hb (M.θ_sq_pos h.outcomes) M.θ_normalized i k
      (M.projected_psd _) M.centered_psd (hp hi) (hp hk) (M.centered_diag_bounds h.small i)
      (M.centered_diag_bounds h.small k) hu hv hw δ
  have hs := Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ d by exact_mod_cast h.outcomes)
  have := b.lower
  have := b.upper
  refine (M.abs_change_H i k δ Y).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  nlinarith [le_mul_of_one_le_left (M.R_nonneg i k Y) hs]

theorem Model.strong_selection (hB : BerryEsseen.{0} B) (hb : 0 ≤ B)
    (h : CorrectionRegime M) (i k : Fin n) (δ : ℝ) :
    (∫ Y, |primaryProduct i k Y| * |M.ΔH i k δ Y| ∂M.P) ≤
      b.strongConstant B / √d + 36 * b.firstR * (M.V * √d) := by
  have he := weighted_affine_le (M.allMoments_primaryProduct i k) (M.allMoments_R i k)
    (M.strong_change_H hB hb h i k δ)
  have := b.lower
  have := b.upper
  refine he.trans ((add_le_add (mul_le_mul_of_nonneg_left (M.weighted_zero i k)
    (by positivity : 0 ≤ 256 * B * ((b.C / b.c) / √d)))
    (mul_le_mul_of_nonneg_left (M.weighted_R_one i k)
      (by positivity : 0 ≤ 36 * √d))).trans_eq ?_)
  unfold Bounds.strongConstant
  ring

end TMO
