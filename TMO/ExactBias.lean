/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import TMO.Oracle
public import TMO.Risk
public import ELU.Probability.ArrayProducts
import Mathlib.Tactic.Ring

/-!
# Exact bias decomposition

In `lem: exact bias decomposition`, replace the selection rule by the
one using the population regression coefficients. Keep the difference
of indicators under the original joint law.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Finset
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

/-- The signed correction for using feasible instead of population coefficients. -/
noncomputable def Model.S (i k : Fin n) (δ : ℝ) : ℝ :=
  ∫ Y, primary Y i * primary Y k *
    ({W | δ ≤ |screening W 0 i k|}.indicator 1 Y -
     {W | δ ≤ |oracleScreen (M.oracle W) i k|}.indicator 1 Y) ∂M.P

/-- The signed correction averaged over all ordered pairs. -/
noncomputable def Model.correction (δ : ℝ) : ℝ :=
  (∑ i, ∑ k, M.S i k δ) / (n : ℝ) ^ 2

theorem Model.measurable_oracle : Measurable M.oracle := by
  unfold oracle regressCols center sampleMean
  fun_prop

theorem measurable_oracleScreen (i k : Fin n) :
    Measurable (fun Z : Fin d → Fin n → ℝ ↦ oracleScreen Z i k) := by
  unfold oracleScreen sampleMean
  fun_prop

/-- The expectation in `eq: oracle selected target product` and the
signed correction for one ordered pair. -/
theorem Model.selected_mean (i k : Fin n) (δ : ℝ) :
    (∫ Y, if δ ≤ |screening Y 0 i k| then center (Y 0) i * center (Y 0) k else 0 ∂M.P) =
      M.centeredCov i k * M.oracleProb i k δ + M.S i k δ := by
  have hs : MeasurableSet {Z : Fin d → Fin n → ℝ | δ ≤ |oracleScreen Z i k|} :=
    measurableSet_le measurable_const (measurable_oracleScreen i k).norm
  have he := M.centered_array.selected_product 0 i k M.oracle_regression.2.symm
    M.measurable_oracle hs (measurable_selected 0 i k δ)
  rw [M.outcomes.diagonal, mul_one] at he
  simpa only [Model.oracleProb, Model.S, Set.preimage_ofPred_eq, primary,
    Set.indicator, Set.mem_ofPred_eq] using he

/-- The identity labeled `eq: bias decomposition state`. -/
theorem Model.exact_bias (δ : ℝ) :
    M.bias δ = (∑ i, ∑ k, (M.centeredCov i k * M.oracleProb i k δ -
      M.units.mat i k)) / (n : ℝ) ^ 2 + M.correction δ := by
  have h (i k : Fin n) := (M.memLp_selected 0 i k δ).integrable one_le_two
  rw [bias, integral_sub ((M.memLp_estimate 0 δ).integrable one_le_two) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  unfold estimate
  rw [integral_div, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ h i k]
  have hrow (i : Fin n) :
      (∫ Y, ∑ k, (if δ ≤ |screening Y 0 i k| then center (Y 0) i *
        center (Y 0) k else 0) ∂M.P) =
      ∑ k, (M.centeredCov i k * M.oracleProb i k δ + M.S i k δ) := by
    rw [integral_finsetSum _ fun k _ ↦ h i k]
    exact sum_congr rfl fun k _ ↦ M.selected_mean i k δ
  simp only [hrow]
  simp only [sum_add_distrib, sum_sub_distrib, V, correction]
  ring

end TMO
