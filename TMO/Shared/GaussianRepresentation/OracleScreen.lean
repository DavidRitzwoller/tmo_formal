/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.GaussianRepresentation.Oracle
public import TMO.Model.Risk
import Mathlib.Tactic.FunProp

/-!
# Screening with population regression coefficients

Apply the same Gram statistic to an arbitrary residual array. Empirical
centering and population centering give different input arrays.
-/

@[expose] public section
open ELU MeasureTheory
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Unprojected screening applied to an array of auxiliary residuals. -/
noncomputable def oracleScreen (Z : Fin d → Fin n → ℝ) (i k : Fin n) : ℝ :=
  sampleMean fun j ↦ Z j i * Z j k

/-- The oracle selection probability in `eq: centered unit covariance`. -/
noncomputable def Model.oracleProb (i k : Fin n) (δ : ℝ) : ℝ :=
  M.P.real {Y | δ ≤ |oracleScreen (M.oracle Y) i k|}

/-- The centered oracle probability in `eq: oracle centered screening probability`. -/
noncomputable def Model.oracleQ (i k : Fin n) (δ : ℝ) : ℝ :=
  M.oracleProb i k δ - gaussianTail δ 0 M.v₀

theorem Model.measurable_oracle : Measurable M.oracle := by
  unfold oracle regressCols center sampleMean
  fun_prop

theorem measurable_oracleScreen (i k : Fin n) :
    Measurable (fun Z : Fin d → Fin n → ℝ ↦ oracleScreen Z i k) := by
  unfold oracleScreen sampleMean
  fun_prop

end TMO
