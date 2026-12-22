/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Model.Moments
public import ELU.Statistics.Decision.RootMeanSquare
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Screening, bias and risk

The selected set uses simultaneous inequalities over null pairs, equivalent
to bounding their finite maximum. Every probability uses the actual observed
data law except the explicitly Gaussian comparison tail.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Feasible selection probability including equality at the threshold. -/
noncomputable def Model.selectedProb (i i' : Fin n) (δ : ℝ) : ℝ :=
  M.P.real {Y | δ ≤ |screening Y 0 i i'|}

/-- The set in the display labeled `eq: selected threshold set`. -/
def Model.thresholds (η : ℝ) : Set ℝ :=
  {δ | 0 ≤ δ ∧ ∀ i i', M.units.mat i i' = 0 → M.selectedProb i i' δ ≤ M.V ^ η}

/-- The deterministic left endpoint of the selected set. -/
noncomputable def Model.endpoint (η : ℝ) : ℝ := sInf (M.thresholds η)

/-- Two-sided Gaussian tail. The third argument is variance. -/
noncomputable def gaussianTail (δ m v : ℝ) : ℝ :=
  (gaussianReal m v.toNNReal).real {z | δ ≤ |z|}

/-- Difference of Gaussian selection probabilities for the specified pair
and the null, using the auxiliary block before orthogonalization. -/
noncomputable def Model.Q (i i' : Fin n) (δ : ℝ) : ℝ :=
  gaussianTail δ (M.units.mat i i') (M.v₀ * (1 + M.units.mat i i' ^ 2)) -
    gaussianTail δ 0 M.v₀

/-- Signed Gaussian approximation to bias, including all diagonal terms. -/
noncomputable def Model.B (δ : ℝ) : ℝ :=
  (∑ i, ∑ i', M.units.mat i i' * (M.Q i i' δ - 1)) / (n : ℝ) ^ 2

/-- Expected signed error of the actual primary estimator. -/
noncomputable def Model.bias (δ : ℝ) : ℝ := ∫ Y, estimate Y 0 δ - M.V ∂M.P

/-- Relative root mean squared error at a fixed threshold. -/
noncomputable def Model.risk (δ : ℝ) : ℝ :=
  Real.sqrt (∫ Y, (estimate Y 0 δ - M.V) ^ 2 ∂M.P) / M.V

/-- The right side of Lemma 4.2, before the comparison constant. -/
noncomputable def Model.biasRate (η : ℝ) : ℝ :=
  d * M.V ^ (1 + η) * Real.log M.V⁻¹ + 1 / Real.sqrt d + s * Real.sqrt d / n

/-- The four terms in the standard deviation and risk bounds. -/
noncomputable def Model.riskRate (η : ℝ) : ℝ :=
  M.V ^ (η / 2) + Real.sqrt (d * M.V ^ (1 + η) * Real.log M.V⁻¹) +
    1 / Real.sqrt d + Real.sqrt (s * Real.sqrt d / n)

/-- A null pair has exactly zero Gaussian probability difference. -/
theorem Model.Q_null {i i' : Fin n} (h : M.units.mat i i' = 0) (δ : ℝ) :
    M.Q i i' δ = 0 := by
  simp [Model.Q, h]

/-- The finite-sample risk reduction in the proof of Theorem 4.1. -/
theorem Model.risk_reduction (δ : ℝ) :
    |M.risk δ - |M.B δ| / M.V| ≤
      Real.sqrt (variance (fun Y ↦ estimate Y 0 δ) M.P) / M.V +
      |(M.bias δ - M.B δ) / M.V| := by
  unfold Model.risk Model.bias
  rw [← sub_div, abs_div, abs_div, abs_of_pos M.target_pos, ← add_div]
  exact div_le_div_of_nonneg_right
    (ELU.abs_rmse_sub_abs_le (M.memLp_estimate 0 δ) M.V (M.B δ)) M.target_pos.le

/-- A finite version of the comparison of the two rates. Both smallness
conditions follow eventually from the bias approximation regime. -/
theorem Model.biasRate_le_riskRate (η : ℝ)
    (h₁ : d * M.V ^ (1 + η) * Real.log M.V⁻¹ ≤ 1) (h₂ : s * Real.sqrt d / n ≤ 1) :
    M.biasRate η ≤ M.riskRate η := by
  unfold Model.biasRate Model.riskRate
  linarith [Real.le_sqrt_self_iff.mpr h₁, Real.le_sqrt_self_iff.mpr h₂,
    Real.rpow_nonneg M.target_pos.le (η / 2)]

/-- Conditional assembly from the uniform bounds of Lemmas 4.2 and 4.3.
Neither bound is a field of the model. -/
theorem Model.risk_of_bias_sd (η C D : ℝ) (hC : 0 ≤ C)
    (h₁ : d * M.V ^ (1 + η) * Real.log M.V⁻¹ ≤ 1) (h₂ : s * Real.sqrt d / n ≤ 1)
    (hb : ∀ δ ∈ M.thresholds η, |(M.bias δ - M.B δ) / M.V| ≤ C * M.biasRate η)
    (hv : ∀ δ ∈ M.thresholds η,
      Real.sqrt (variance (fun Y ↦ estimate Y 0 δ) M.P) / M.V ≤ D * M.riskRate η) :
    ∀ δ ∈ M.thresholds η, |M.risk δ - |M.B δ| / M.V| ≤ (C + D) * M.riskRate η := by
  intro δ hδ
  rw [add_comm C D, add_mul]
  exact (M.risk_reduction δ).trans (add_le_add (hv δ hδ)
    ((hb δ hδ).trans (mul_le_mul_of_nonneg_left (M.biasRate_le_riskRate η h₁ h₂) hC)))

end TMO
