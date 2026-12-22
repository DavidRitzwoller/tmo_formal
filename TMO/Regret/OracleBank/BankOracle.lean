/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.Selector.Selector
public import TMO.Variance.PopulationOracle.PopulationSupport
public import ELU.Probability.Gaussian.QuadraticForms.IndependentQuadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The fixed-bank oracle objects

Use population residuals in the screening matrix and empirically
centered observations in the quadratic form. The same empirical
weights appear in both penalties.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real ELU
namespace TMO
variable {b : Bounds} {n d s g : ℕ} (M : Model b n d s)

/-- The symmetric indicator matrix in `eq: fixed bank oracle calibration objects`. -/
noncomputable def bankMatrix (δ : ℝ) (Z : Fin d → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ if δ ≤ |oracleScreen Z i k| then 1 else 0

theorem bankMatrix_symm (δ : ℝ) (Z : Fin d → Fin n → ℝ) (i k : Fin n) :
    bankMatrix δ Z i k = bankMatrix δ Z k i := by
  have he : oracleScreen Z i k = oracleScreen Z k i := by
    simp only [oracleScreen, mul_comm]
  simp only [bankMatrix, Matrix.of_apply]
  rw [he]

theorem measurable_bankMatrix (δ : ℝ) (i k : Fin n) :
    Measurable (fun Z : Fin d → Fin n → ℝ ↦ bankMatrix δ Z i k) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_oracleScreen i k).norm)
    measurable_const measurable_const

/-- Residuals after population regression on outcome j. -/
noncomputable def Model.bankResidual (j : Fin (d + 1)) (Y : Data n d) :=
  regressCols M.outcomes.mat j j.succAbove (fun k i ↦ Y k i - M.mean k)

/-- The oracle with the same choice of primary outcome as its feasible counterpart. -/
noncomputable def Model.bankEstimate (j : Fin (d + 1)) (δ : ℝ) (Y : Data n d) : ℝ :=
  quadraticValue (bankMatrix δ (M.bankResidual j Y)) (center (Y j)) / (n : ℝ) ^ 2

theorem Model.bankResidual_zero (Y : Data n d) : M.bankResidual 0 Y = M.populationOracle Y := by
  funext j i
  simp only [bankResidual, populationOracle, regressCols, Fin.zero_succAbove]

theorem Model.bankEstimate_zero (δ : ℝ) : M.bankEstimate 0 δ = M.populationEstimate δ := by
  funext Y
  simp only [bankEstimate, bankResidual_zero, quadraticValue, bankMatrix, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, populationEstimate, primaryProduct, primary]

noncomputable def Model.bankValues (δ : ℝ) (Y : Data n d) (j : Fin d) : ℝ :=
  M.bankEstimate j.succ δ Y

noncomputable def Model.bankPenalty (δ : ℝ) (Y : Data n d) : ℝ :=
  weightedRMS (penaltyWeight Y) fun j ↦ M.bankValues δ Y j - M.populationEstimate δ Y

/-- The primary oracle screening matrix. -/
noncomputable def Model.bankScreen (δ : ℝ) (Y : Data n d) : Matrix (Fin n) (Fin n) ℝ :=
  bankMatrix δ (M.populationOracle Y)

/-- Conditional mean of the primary oracle quadratic form. -/
noncomputable def Model.bankTrace (δ : ℝ) (Y : Data n d) : ℝ :=
  (M.bankScreen δ Y * M.centeredCov).trace / (n : ℝ) ^ 2

/-- S in `eq: fixed bank oracle calibration objects`. -/
noncomputable def Model.bankScale (δ : ℝ) (Y : Data n d) : ℝ :=
  √(2 * (M.bankScreen δ Y * M.centeredCov * M.bankScreen δ Y * M.centeredCov).trace) /
    (n : ℝ) ^ 2

theorem Model.bankScale_nonneg (δ : ℝ) (Y : Data n d) : 0 ≤ M.bankScale δ Y :=
  div_nonneg (sqrt_nonneg _) (sq_nonneg _)

/-- Conditional Chebyshev bound for the primary deviation in
`lem: fixed multiplier calibration`. -/
theorem Model.bankScale_tail (δ : ℝ) {K : ℝ} (hk : 0 < K) :
    M.P.real {Y | K * M.bankScale δ Y < |M.populationEstimate δ Y - M.bankTrace δ Y|} ≤
      1 / K ^ 2 := by
  have ht := M.primary_vector.independent_quadratic_tail
    M.measurable_populationOracle.aemeasurable M.population_regression.2 (bankMatrix δ)
    (measurable_bankMatrix δ) (bankMatrix_symm δ) M.centered_symm hk
  rw [← M.bankEstimate_zero δ]
  refine le_trans (measureReal_mono ?_) ht
  intro Y hY
  simp only [Set.mem_ofPred_eq, bankScale, bankTrace, bankScreen, bankEstimate,
    bankResidual_zero, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ)),
    ← mul_div_assoc, div_lt_div_iff_of_pos_right (sq_pos_of_pos M.n_pos)] at hY
  exact hY

end TMO
