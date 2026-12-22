/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Model.Moments
public import ELU.Statistics.Regression.GaussianRegression
public import ELU.Probability.Gaussian.Arrays.GaussianCentering

/-!
# Oracle and feasible projection

The proof of the exact feasible screening representation starts with the
centered array. Regression on column zero gives an independent oracle
residual. Given the primary vector, the feasible residual is a deterministic
linear map of that array.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Matrix
open scoped Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- The primary empirical residual vector. -/
noncomputable def primary (Y : Data n d) : Fin n → ℝ := center (Y 0)

/-- The covariance matrix of a column after empirical centering. -/
noncomputable def Model.centeredCov : Matrix (Fin n) (Fin n) ℝ :=
  centeringMatrix n * M.units.mat * (centeringMatrix n)ᵀ

/-- The auxiliary outcome covariance after population regression on column zero. -/
noncomputable def Model.auxCov : Matrix (Fin d) (Fin d) ℝ :=
  residualCov M.outcomes.mat 0 Fin.succ

/-- The centered oracle residual array in the exact representation. -/
noncomputable def Model.oracle (Y : Data n d) : Fin d → Fin n → ℝ :=
  regressCols M.outcomes.mat 0 Fin.succ (fun j ↦ center (Y j))

/-- The matrix denoted by H with subscripts n and zero in the appendix. -/
noncomputable def projection (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (residualWeight x)

/-- The covariance factor given primary residual x. -/
noncomputable def Model.projectedCov (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  projection x * M.centeredCov * (projection x)ᵀ

/-- Screening at a fixed primary vector and a given oracle residual array. -/
noncomputable def projectedScreen (x : Fin n → ℝ) (z : Fin d → Fin n → ℝ)
    (i k : Fin n) : ℝ :=
  sampleMean fun j ↦ mixRows (projection x) z j i * mixRows (projection x) z j k

/-- Empirical centering preserves Gaussianity and acts only on the unit factor. -/
theorem Model.centered_array :
    GaussianArray M.P (fun Y j ↦ center (Y j)) M.centeredCov M.outcomes.mat :=
  gaussianArray_center (X := id) IsGaussian.hasGaussianLaw_id M.mean M.mean_eq M.proportional

/-- The full oracle array is independent of the primary residual vector. -/
theorem Model.oracle_regression :
    GaussianArray M.P M.oracle M.centeredCov M.auxCov ∧ IndepFun M.oracle primary M.P := by
  apply M.centered_array.regress 0 Fin.succ (M.outcomes.diagonal 0)
  intro j
  exact M.outcomes.psd.1.apply 0 j.succ

/-- Projected residual law when the primary vector is fixed. -/
theorem Model.projected_array (x : Fin n → ℝ) :
    GaussianArray M.P (fun Y ↦ mixRows (projection x) (M.oracle Y))
      (M.projectedCov x) M.auxCov :=
  M.oracle_regression.1.rows (projection x)

/-- The feasible statistic equals the projected oracle statistic pointwise
on the event used to define the slope. -/
theorem Model.screening_eq_projected (Y : Data n d) (hv : 0 < ∑ k, primary Y k ^ 2)
    (i k : Fin n) :
    screening Y 0 i k = projectedScreen (primary Y) (M.oracle Y) i k := by
  have he (j : Fin d) (l : Fin n) : residualize (Y j.succ) (Y 0) l =
      mixRows (projection (primary Y)) (M.oracle Y) j l :=
    residualize_eq_project_sub _ _ (M.outcomes.mat 0 j.succ) hv _
  simp only [screening, Fin.zero_succAbove, he, projectedScreen]

/-- The centering matrices disappear on both sides of the projected covariance. -/
theorem Model.projectedCov_eq (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    M.projectedCov x = projection x * M.units.mat * (projection x)ᵀ := by
  have he : projection x * centeringMatrix n = projection x :=
    residualWeight_mul_centeringMatrix x hx
  unfold Model.projectedCov Model.centeredCov
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.mul_assoc,
    ← Matrix.transpose_mul, he]

/-- Measurability of the joint event used in conditioning. -/
theorem measurable_projectedScreen (i k : Fin n) :
    Measurable (fun z : (Fin n → ℝ) × (Fin d → Fin n → ℝ) ↦
      projectedScreen z.1 z.2 i k) := by
  simp only [projectedScreen, sampleMean, mixRows, projection, Matrix.of_apply,
    residualWeight, centerWeight]
  fun_prop

theorem measurable_primary : Measurable (primary (n := n) (d := d)) := by
  unfold primary center sampleMean
  fun_prop

end TMO
