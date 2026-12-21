/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module


public import TMO.ScreeningLaw
public import ELU.Probability.WeightedRemainder

/-!
# Three terms of the signed feasible residualization correction

The partition in `eq: feasible residualization exact aggregate decomposition`
uses the original spatial covariance. The diagonal is in the non-null part.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Finset Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

theorem Model.allMoments_projected (i k : Fin n) :
    AllMoments M.P (fun Y ↦ M.projectedCov (primary Y) i k) := by
  simpa only [entryChange, sub_add_cancel] using
    (M.allMoments_entryChange i k).add (allMoments_const (M.centeredCov i k))

theorem Model.allMoments_change_scale (i k : Fin n) : AllMoments M.P (M.Δψ i k) :=
  ((M.allMoments_projected i i).mul (M.allMoments_projected k k)).sqrt.sub
    (allMoments_const _)

theorem Model.allMoments_change_H (i k : Fin n) (δ : ℝ) :
    AllMoments M.P (M.ΔH i k δ) :=
  (allMoments_const 1).of_abs_le (M.measurable_change_H i k δ).aestronglyMeasurable
    (.of_forall (M.abs_change_H i k δ))

/-- Product-weighted change in geometric scale. -/
noncomputable def Model.scaleEffect (i k : Fin n) : ℝ :=
  ∫ Y, primaryProduct i k Y * M.Δψ i k Y ∂M.P

/-- The remainder after removing the scale derivative. -/
noncomputable def Model.HRemainder (i k : Fin n) (δ : ℝ) (Y : Data n d) : ℝ :=
  M.ΔH i k δ Y - M.β δ * M.Δψ i k Y

/-- The scale term on the original nulls. -/
noncomputable def Model.nullScale : ℝ :=
  (∑ i, ∑ k, if M.units.mat i k = 0 then M.scaleEffect i k else 0) / (n : ℝ) ^ 2

/-- The signed non-null term. -/
noncomputable def Model.sparseEffect (δ : ℝ) : ℝ :=
  (∑ i, ∑ k, if M.units.mat i k = 0 then 0 else
    ∫ Y, primaryProduct i k Y * M.ΔH i k δ Y ∂M.P) / (n : ℝ) ^ 2

/-- The signed remainder on the original nulls. -/
noncomputable def Model.nullEffect (δ : ℝ) : ℝ :=
  (∑ i, ∑ k, if M.units.mat i k = 0 then
    ∫ Y, primaryProduct i k Y * M.HRemainder i k δ Y ∂M.P else 0) / (n : ℝ) ^ 2

theorem Model.S_sub_scale (i k : Fin n) (δ : ℝ) :
    M.S i k δ - M.β δ * M.scaleEffect i k =
      ∫ Y, primaryProduct i k Y * M.HRemainder i k δ Y ∂M.P := by
  have hw := M.allMoments_primaryProduct i k
  rw [M.S_eq_change_H, scaleEffect, ← integral_const_mul, ← integral_sub
    (hw.mul (M.allMoments_change_H i k δ)).integrable
    ((hw.mul (M.allMoments_change_scale i k)).const_mul _).integrable]
  simp only [HRemainder, mul_sub, mul_left_comm]

/-- The exact signed partition before applying bounds to the three terms. -/
theorem Model.feasible_decomposition (δ : ℝ) :
    M.correction δ = M.β δ * M.nullScale + M.sparseEffect δ + M.nullEffect δ := by
  have he (i k : Fin n) : M.S i k δ =
      M.β δ * (if M.units.mat i k = 0 then M.scaleEffect i k else 0) +
      (if M.units.mat i k = 0 then 0 else ∫ Y, primaryProduct i k Y * M.ΔH i k δ Y ∂M.P) +
      (if M.units.mat i k = 0 then
        ∫ Y, primaryProduct i k Y * M.HRemainder i k δ Y ∂M.P else 0) := by
    by_cases h : M.units.mat i k = 0
    · simp [h, ← M.S_sub_scale]
    · simp [h, M.S_eq_change_H]
  unfold correction nullScale sparseEffect nullEffect
  simp_rw [he, sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]

end TMO
