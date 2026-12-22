/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.GaussianRepresentation.Oracle
public import ELU.Probability.Gaussian.Arrays.GaussianRotation
import ELU.Probability.Gaussian.Arrays.GaussianContrasts
import ELU.Algebra.Projections.ResidualCovariance

/-!
# Positivity and the exact projected screening representation

The Schur complement retains the conditioning constants. Every projected
coordinate has positive variance almost surely because a zero projection
row would force equal primary observations at two other indices.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Positive definiteness follows from the model's quadratic lower bound. -/
theorem Correlation.posDef (A : Correlation b n) : A.mat.PosDef :=
  posDef_of_quadratic_lower A.psd.1 b.lower A.lower

/-- The lower spectral bound is inherited by the Schur complement. -/
theorem Model.aux_lower (x : Fin d → ℝ) :
    b.c * (∑ j, x j ^ 2) ≤ ∑ j, ∑ l, x j * M.auxCov j l * x l :=
  residualCov_lower M.outcomes.psd.1 (M.outcomes.diagonal 0) b.lower.le M.outcomes.lower x

/-- The corresponding upper spectral bound. -/
theorem Model.aux_upper (x : Fin d → ℝ) :
    (∑ j, ∑ l, x j * M.auxCov j l * x l) ≤ b.C * (∑ j, x j ^ 2) :=
  residualCov_upper M.outcomes.psd.1 (M.outcomes.diagonal 0) M.outcomes.upper x

/-- All auxiliary eigenvalues are positive. -/
theorem Model.aux_posDef : M.auxCov.PosDef :=
  posDef_of_quadratic_lower (residualCov_isHermitian M.outcomes.psd.1) b.lower M.aux_lower

/-- The weights in the rotated representation. -/
noncomputable def Model.θ : Fin d → ℝ := M.aux_posDef.1.eigenvalues

/-- On this event the regression slope is unique and the projected diagonal
is strictly positive. -/
def GoodPrimary (x : Fin n → ℝ) : Prop :=
  (∑ i, x i) = 0 ∧ 0 < (∑ i, x i ^ 2) ∧ ∀ i, residualWeight x i ≠ 0

/-- The good event is measurable in the primary vector. -/
theorem measurableSet_goodPrimary : MeasurableSet {x : Fin n → ℝ | GoodPrimary x} := by
  have hsum : Measurable (fun x : Fin n → ℝ ↦ ∑ i, x i) := by fun_prop
  have hsq : Measurable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) := by fun_prop
  simp only [GoodPrimary, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (measurableSet_eq_fun hsum measurable_const)
    (MeasurableSet.inter (measurableSet_lt measurable_const hsq) ?_)
  refine MeasurableSet.iInter fun i ↦ ?_
  have hm : Measurable (fun x : Fin n → ℝ ↦ residualWeight x i) := by
    unfold residualWeight
    fun_prop
  exact (measurableSet_eq_fun hm measurable_const).compl

/-- The event used in the continuity proof has probability one. -/
theorem Model.ae_goodPrimary : ∀ᵐ Y ∂M.P, GoodPrimary (primary Y) := by
  have hg : HasGaussianLaw (fun Y ↦ Y 0) M.P :=
    IsGaussian.hasGaussianLaw_id.map
      (ContinuousLinearMap.proj 0 : Data n d →L[ℝ] (Fin n → ℝ))
  have hc (i k : Fin n) : cov[fun Y ↦ Y 0 i, fun Y ↦ Y 0 k; M.P] = M.units.mat i k := by
    rw [M.proportional, M.outcomes.diagonal, mul_one]
  filter_upwards [gaussian_ae_injective hg hc M.units.posDef] with Y hy
  exact ⟨sum_center _, center_projection_nonzero M.three_le hy⟩

/-- Apply the unit covariance lower bound to each projected coordinate vector. -/
theorem Model.projected_diag_pos {x : Fin n → ℝ} (hx : GoodPrimary x) (i : Fin n) :
    0 < M.projectedCov x i i := by
  rw [M.projectedCov_eq x hx.1, congruence_apply]
  exact (mul_pos b.lower (sum_sq_pos_of_ne_zero (hx.2.2 i))).trans_le
    (M.units.lower (projection x i))

/-- Exact weighted Gaussian Gram representation at every fixed primary vector.
The same independent Gaussian columns work simultaneously for every pair. -/
theorem Model.projected_representation (x : Fin n → ℝ) :
    ∃ G : Data n d → Fin d → Fin n → ℝ,
      GaussianArray M.P G (M.projectedCov x) (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      iIndepFun (fun j Y ↦ G Y j) M.P ∧
      ∀ Y i k, projectedScreen x (M.oracle Y) i k =
        (∑ j, M.θ j * (G Y j i * G Y j k)) / d := by
  obtain ⟨G, hg, hi, he⟩ := (M.projected_array x).weighted_gram M.aux_posDef
  exact ⟨G, hg, hi, fun Y i k ↦ congrArg (fun t : ℝ ↦ t / d) (he Y i k)⟩

/-- Display `eq: exact screening pair parameters`. -/
noncomputable def ψ (Ξ : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) : ℝ :=
  √(Ξ i i * Ξ k k)

/-- Real division gives the manuscript's value zero at zero scale. -/
noncomputable def ρ (Ξ : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) : ℝ :=
  Ξ i k / ψ Ξ i k

/-- Measurability of the fixed-vector covariance entries. -/
theorem Model.measurable_projectedCov (M : Model b n d s) (i k : Fin n) :
    Measurable (fun x ↦ M.projectedCov x i k) := by
  simp only [projectedCov, congruence_apply, projection, Matrix.of_apply, residualWeight]
  fun_prop

end TMO
