/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.Projection.ProjectionMoments
public import ELU.Probability.Moments.MaximumMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primary products as weights in covariance perturbation estimates

The maximum R is the one in `eq: feasible covariance perturbation magnitude`.
The argument uses the same primary draw for the weight and the projection.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Real
open scoped ENNReal
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- The product of the two primary coordinates. -/
noncomputable def primaryProduct (i k : Fin n) (Y : Data n d) : ℝ :=
  primary Y i * primary Y k

theorem Model.allMoments_primaryProduct (i k : Fin n) :
    AllMoments M.P (primaryProduct i k) :=
  (allMoments_gaussian (M.primary_vector.joint.eval i)).mul
    (allMoments_gaussian (M.primary_vector.joint.eval k))

/-- The largest of the three entry changes in the two-coordinate block. -/
noncomputable def Model.R (i k : Fin n) (Y : Data n d) : ℝ :=
  max (max |M.entryChange i i Y| |M.entryChange k k Y|) |M.entryChange i k Y|

theorem Model.R_nonneg (i k : Fin n) (Y : Data n d) : 0 ≤ M.R i k Y :=
  (abs_nonneg _).trans (le_max_right _ _)

theorem Model.R_bounds (i k : Fin n) (Y : Data n d) :
    |M.entryChange i i Y| ≤ M.R i k Y ∧ |M.entryChange k k Y| ≤ M.R i k Y ∧
      |M.entryChange i k Y| ≤ M.R i k Y :=
  ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    le_max_right _ _⟩

theorem Model.allMoments_R (i k : Fin n) : AllMoments M.P (M.R i k) :=
  ((M.allMoments_entryChange i i).abs.max (M.allMoments_entryChange k k).abs).max
    (M.allMoments_entryChange i k).abs

theorem Model.R_norm (i k : Fin n) {m : ℕ} (hm : 0 < m) :
    lpNorm (M.R i k) (2 * m) M.P ≤ 3 * b.momentConstant * m * M.V := by
  have hp : (1 : ℝ≥0∞) ≤ 2 * m := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  have ht : (2 : ℝ≥0∞) * m ≠ ∞ := ENNReal.mul_ne_top (by simp) (by simp)
  have ha (j l : Fin n) := (M.allMoments_entryChange j l).abs
  have hh (j l : Fin n) :
      lpNorm (fun Y ↦ |M.entryChange j l Y|) (2 * m) M.P ≤ b.momentConstant * m * M.V := by
    rw [lpNorm_fun_abs (M.allMoments_entryChange j l).integrable.aestronglyMeasurable]
    exact (M.projection_moments j l hm).2
  exact (lpNorm_max_le (((ha i i).max (ha k k)) _ ht) (ha i k _ ht) hp).trans
    ((add_le_add ((lpNorm_max_le (ha i i _ ht) (ha k k _ ht) hp).trans
      (add_le_add (hh i i) (hh k k))) (hh i k)).trans_eq (by ring))

/-- Cauchy–Schwarz with the primary product as weight. -/
theorem Model.weighted_moment (i k : Fin n) {X : Data n d → ℝ} (hx : AllMoments M.P X)
    {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : lpNorm X (2 * m) M.P ≤ r) :
    (∫ Y, |primaryProduct i k Y| * |X Y| ^ m ∂M.P) ≤ √3 * b.C ^ 2 * r ^ m := by
  refine (weighted_power_le (M.allMoments_primaryProduct i k 2 (by simp)) hx hm).trans ?_
  exact mul_le_mul (M.primary_product_norm i k) (pow_le_pow_left₀ lpNorm_nonneg hr _)
    (pow_nonneg lpNorm_nonneg _) (by positivity)

/-- Each order is allowed. Orders one and two give the weighted
bounds in `lem: projection residualization bounds`. -/
theorem Model.weighted_entry (i k j l : Fin n) {m : ℕ} (hm : 0 < m) :
    (∫ Y, |primaryProduct i k Y| * |M.entryChange j l Y| ^ m ∂M.P) ≤
      √3 * b.C ^ 2 * (b.momentConstant * m * M.V) ^ m :=
  M.weighted_moment i k (M.allMoments_entryChange j l) hm (M.projection_moments j l hm).2

/-- Bound for `eq: projection weighted high moments`. -/
theorem Model.weighted_R (i k : Fin n) {m : ℕ} (hm : 0 < m) :
    (∫ Y, |primaryProduct i k Y| * M.R i k Y ^ m ∂M.P) ≤
      √3 * b.C ^ 2 * (3 * b.momentConstant * m * M.V) ^ m := by
  simpa only [abs_of_nonneg (M.R_nonneg i k _)] using
    M.weighted_moment i k (M.allMoments_R i k) hm (M.R_norm i k hm)

/-- The weight at order zero in `eq: projection weighted zeroth moment`. -/
theorem Model.weighted_zero (i k : Fin n) :
    (∫ Y, |primaryProduct i k Y| ∂M.P) ≤ √3 * b.C ^ 2 := by
  have hu : lpNorm (fun _ : Data n d ↦ (1 : ℝ)) (2 * (↑(1 : ℕ) : ℝ≥0∞)) M.P ≤ 1 := by
    norm_num [lpNorm_const]
  simpa using M.weighted_moment i k (allMoments_const 1) (m := 1) one_pos hu

/-- The first and second weighted moments together with the fourth
moment norm. These are the remaining displays of
`lem: projection residualization bounds`. -/
theorem Model.projection_low_moments (i k j l : Fin n) :
    lpNorm (M.entryChange j l) 4 M.P +
      (∫ Y, |primaryProduct i k Y| * |M.entryChange j l Y| ∂M.P) ≤
        (2 + √3 * b.C ^ 2) * b.momentConstant * M.V ∧
    (∫ Y, |primaryProduct i k Y| * |M.entryChange j l Y| ^ 2 ∂M.P) ≤
      4 * √3 * b.C ^ 2 * b.momentConstant ^ 2 * M.V ^ 2 := by
  have h4 := (M.projection_moments j l (m := 2) (by decide)).2
  have h1 := M.weighted_entry i k j l (m := 1) one_pos
  have h2 := M.weighted_entry i k j l (m := 2) (by decide)
  norm_num only [Nat.cast_one, Nat.cast_ofNat, mul_one, pow_one] at h4 h1 h2
  exact ⟨(add_le_add h4 h1).trans_eq (by ring), h2.trans_eq (by ring)⟩

end TMO
