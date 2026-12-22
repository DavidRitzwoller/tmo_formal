/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.Screening.ScreeningLaw
public import TMO.Bias.Decomposition.ExactBias
public import ELU.Analysis.Inequalities.WeightedRemainder

/-!
# Three terms of the signed feasible residualization correction

The partition in `eq: feasible residualization exact aggregate decomposition`
uses the original spatial covariance. The diagonal is in the non-null part.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Finset Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- The signed correction is the original primary product times the
difference of the two conditional probabilities, averaged over the data. -/
theorem Model.S_eq_change_H (i k : Fin n) (δ : ℝ) :
    M.S i k δ = ∫ Y, primaryProduct i k Y * M.ΔH i k δ Y ∂M.P := by
  let p (x : Fin n → ℝ) (z : Fin d → Fin n → ℝ) := δ ≤ |projectedScreen x z i k|
  let q (_ : Fin n → ℝ) (z : Fin d → Fin n → ℝ) := δ ≤ |oracleScreen z i k|
  have ht := integral_weighted_selection_change (p := p) (q := q)
    M.oracle_regression.2.symm measurable_primary M.measurable_oracle
    (f := fun x ↦ x i * x k) (by fun_prop) (M.allMoments_primaryProduct i k).integrable
    (measurableSet_le measurable_const (measurable_projectedScreen i k).norm)
    (measurableSet_le measurable_const ((measurable_oracleScreen i k).comp measurable_snd).norm)
  refine Eq.trans ?_ (ht.trans ?_)
  · apply integral_congr_ae
    filter_upwards [M.ae_goodPrimary] with Y hY
    simp only [Set.indicator, Pi.one_apply, Set.mem_ofPred_eq, p, q,
      M.screening_eq_projected Y hY.2.1 i k]
  · apply integral_congr_ae
    filter_upwards with Y
    change primaryProduct i k Y * (M.P.real {W | δ ≤ |projectedScreen
      (primary Y) (M.oracle W) i k|} - M.oracleProb i k δ) = _
    rw [M.projected_H, M.oracle_H]
    rfl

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
