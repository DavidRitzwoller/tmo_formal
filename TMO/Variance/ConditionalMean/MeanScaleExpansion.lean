/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalMean.ConditionalMeanMoments
public import TMO.Variance.ConditionalMean.ConditionalMeanTerms
public import ELU.Analysis.Inequalities.GeometricMeanExpansion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Population scale expansion and weighted norm bounds
-/

@[expose] public section
open MeasureTheory ELU Real Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- The coefficients for the weighted first order and quadratic bounds. -/
noncomputable def Bounds.rawFirst (b : Bounds) : ℝ :=
  (2 * b.C + 1) * (√3 * b.C ^ 2) + 4 * b.C ^ 2 * (6 * b.momentConstant)

noncomputable def Bounds.rawSecond (b : Bounds) : ℝ :=
  16 * (2 * b.C + 1) ^ 2 * (√3 * b.C ^ 2) +
    16 * (4 * b.C ^ 2 * (12 * b.momentConstant) ^ 2)

theorem Bounds.rawFirst_nonneg (b : Bounds) : 0 ≤ b.rawFirst := by
  have := b.momentConstant_pos
  have := b.upper
  unfold rawFirst
  positivity

theorem Bounds.rawSecond_nonneg (b : Bounds) : 0 ≤ b.rawSecond := by
  unfold rawSecond
  positivity

theorem Model.raw_linear_bound (i j : Fin n) (Y : Data n d) :
    |M.rawLinear i j Y| ≤ M.D + M.R i j Y := by
  obtain ⟨hi,hj⟩ := M.projected_diagonal i j Y
  rw [rawLinear, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hi, hj, abs_add_le (M.projectedCov (primary Y) i i - 1)
    (M.projectedCov (primary Y) j j - 1)]

/-- `eq: conditional mean scale expansion`. -/
theorem Model.raw_scale_bound (i j : Fin n) (Y : Data n d) :
    |M.rawScale i j Y - M.rawLinear i j Y| ≤ 16 * M.D ^ 2 + 16 * M.R i j Y ^ 2 := by
  obtain ⟨hi,hj⟩ := M.projected_diagonal i j Y
  have he := geometric_mean_remainder (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : |(1 : ℝ) - 1| ≤ 0) (by norm_num : |(1 : ℝ) - 1| ≤ 0)
    ((M.projected_psd _).diag_nonneg (i := i)) ((M.projected_psd _).diag_nonneg (i := j)) hi hj
  simp only [one_mul, sqrt_one, mul_zero, zero_mul, zero_add] at he
  exact he.trans (by nlinarith only [sq_nonneg (M.D - M.R i j Y)])

/-- Weighted linear comparison used for both scales and support probabilities. -/
theorem Model.weighted_raw_first (i j : Fin n) {F : Data n d → ℝ} {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hF : ∀ Y, |F Y| ≤ a + c * (M.D + M.R i j Y)) :
    lpNorm (fun Y ↦ primaryProduct i j Y * F Y) 2 M.P ≤
      a * (√3 * b.C ^ 2) + c * b.rawFirst * M.V := by
  have := M.D_pos
  have ht := lpNorm_weighted_affine (M.allMoments_primaryProduct i j) (M.allMoments_R i j)
    (by positivity : 0 ≤ a + c * M.D) hc (M.R_nonneg i j) (q := 1) (Y := F)
    (fun Y ↦ (hF Y).trans_eq (by ring)) (M.primary_product_norm i j)
    (M.product_R_norm i j one_pos)
  refine ht.trans_eq ?_
  unfold D Bounds.rawFirst
  push_cast
  ring

theorem Model.weighted_raw_linear (i j : Fin n) :
    lpNorm (fun Y ↦ primaryProduct i j Y * M.rawLinear i j Y) 2 M.P ≤
      b.rawFirst * M.V := by
  simpa only [zero_mul, zero_add, one_mul] using
    M.weighted_raw_first i j (F := M.rawLinear i j) (le_refl (0 : ℝ)) zero_le_one
      (fun Y ↦ by simpa using M.raw_linear_bound i j Y)

/-- Weighted quadratic error, as in `eq: conditional mean weighted quadratic moment`. -/
theorem Model.weighted_raw_quadratic (i j : Fin n) :
    lpNorm (fun Y ↦ primaryProduct i j Y * (M.rawScale i j Y - M.rawLinear i j Y)) 2 M.P ≤
      b.rawSecond * M.V ^ 2 := by
  have ht := lpNorm_weighted_affine (M.allMoments_primaryProduct i j) (M.allMoments_R i j)
    (by positivity : 0 ≤ 16 * M.D ^ 2) (by norm_num : (0 : ℝ) ≤ 16) (M.R_nonneg i j)
    (q := 2) (M.raw_scale_bound i j) (M.primary_product_norm i j)
    (M.product_R_norm i j (by decide : 0 < 2))
  refine ht.trans_eq ?_
  unfold D Bounds.rawSecond
  push_cast
  ring

end TMO
