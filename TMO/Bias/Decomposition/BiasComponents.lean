/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.Decomposition.BiasAggregation
public import TMO.Model.BiasRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two estimates used in the bias proof

Isolate both inputs from `lem: decomposition approximation` with
separate constants. Aggregate the first over the centered weights,
then absorb the final logarithmic square from the signed correction.
-/

@[expose] public section
open Filter Real
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {K H η : ℝ}

/-- Part (i). The approximation is uniform in the pair and threshold. -/
def Model.OracleApproximation (K : ℝ) : Prop :=
  ∀ (i k : Fin n) (δ : ℝ), 0 ≤ δ →
    |M.oracleQ i k δ - M.Q i k δ| ≤ K * (1 / √d + M.V * √d)

/-- Part (ii), prior to normalization by the target variance. -/
def Model.FeasibleCorrection (η H : ℝ) : Prop :=
  ∀ δ ∈ M.thresholds η, |M.correction δ| ≤ H *
    (M.V / √d + (s : ℝ) / n * M.V * √d +
      M.V ^ (2 + η) * (d * log M.V⁻¹ + log M.V⁻¹ ^ 2))

/-- A common constant for the first two remainders. -/
noncomputable def Bounds.preCorrection (b : Bounds) (K : ℝ) : ℝ :=
  2 * (2 * b.C + 1) + (3 * b.C + 1) * K * (1 + b.C)

/-- The relative size of the shift in the normal comparison is at most
a fixed multiple of the sparsity term. -/
theorem Model.target_mul_sqrt_le :
    M.V * √d ≤ b.C * (s * √d / n) := by
  have hc := b.upper
  have hn := M.n_pos
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast M.sparsity_pos
  calc
    _ ≤ b.C / n * √d := mul_le_mul_of_nonneg_right M.target_bounds.2 (sqrt_nonneg _)
    _ ≤ b.C / n * √d * s := le_mul_of_one_le_right (by positivity) hs
    _ = _ := by field_simp

/-- The estimate in `eq: bias pre S bound` with an explicit constant. -/
theorem Model.bias_pre_correction (hd : 1 ≤ d) (hK : 0 ≤ K)
    (ha : M.OracleApproximation K) (δ : ℝ) (hδ : 0 ≤ δ) :
    |M.bias δ - M.B δ - M.correction δ| ≤
      b.preCorrection K * (M.V * (1 / √d + s * √d / n)) := by
  have hc := b.upper
  have hn := M.n_pos
  have hv := M.target_pos
  have hr : 1 ≤ √d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  have hs : (s : ℝ) / n ≤ 1 / √d + s * √d / n :=
    le_add_of_nonneg_of_le (by positivity) (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hr) hn.le)
  have hu : 1 / √d + M.V * √d ≤ (1 + b.C) * (1 / √d + s * √d / n) := by
    linarith [M.target_mul_sqrt_le, show 0 ≤ b.C * (1 / √d) by positivity,
      show 0 ≤ (s : ℝ) * √d / n by positivity]
  rw [M.bias_decomposition]
  refine (abs_add_le _ _).trans ?_
  rw [Bounds.preCorrection, add_mul]
  apply add_le_add
  · refine (M.centeringError_le δ).trans ?_
    rw [mul_comm ((s : ℝ) / n)]
    gcongr
  · refine (M.tailError_le δ (r := K * (1 / √d + M.V * √d))
      (by positivity) (fun i k ↦ ha i k δ hδ)).trans ?_
    calc
      _ ≤ (3 * b.C + 1) * M.V * (K * ((1 + b.C) * (1 / √d + s * √d / n))) := by
        gcongr
      _ = _ := by ring

/-- Sum of the feasible correction rates after the logarithmic square
is bounded in the two regimes of the proof. -/
theorem Model.correction_rate_le
    (hl : M.V ^ (1 + η) * log M.V⁻¹ ^ 2 ≤ d * M.V ^ (1 + η) * log M.V⁻¹ + 1 / √d) :
    M.V / √d + (s : ℝ) / n * M.V * √d +
      M.V ^ (2 + η) * (d * log M.V⁻¹ + log M.V⁻¹ ^ 2) ≤ 2 * (M.V * M.biasRate η) := by
  have hp : M.V ^ (2 + η) = M.V * M.V ^ (1 + η) := by
    rw [show (2 : ℝ) + η = 1 + (1 + η) by ring, Real.rpow_add M.target_pos, Real.rpow_one]
  have hv := M.target_pos
  rw [hp, biasRate]
  have ht := mul_le_mul_of_nonneg_left hl hv.le
  have he : 0 ≤ M.V * ((s : ℝ) * √d / n) := by positivity
  simp only [div_eq_mul_inv] at ht he ⊢
  linarith only [ht, he]

end TMO
