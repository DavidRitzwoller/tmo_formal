/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.BlockAveraging
public import ELU.Statistics.Decision.WeightedRMS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted contrasts against a common reference
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Finset
open ELU
namespace TMO
variable {m : ℕ} {q : Fin m → ℝ} {c : ℝ}

/-- A square bound for an error and the weighted root mean square of
contrasts against a common scalar. The scalar error r may be centered. -/
noncomputable def contrastLoss (c : ℝ) (x : Fin m → ℝ) (y r : ℝ) : ℝ :=
  2 * r ^ 2 + 4 / c * (sampleMean (fun j ↦ x j ^ 2) + y ^ 2)

theorem contrastLoss_nonneg (hc : 0 < c) (x : Fin m → ℝ) (y r : ℝ) :
    0 ≤ contrastLoss c x y r := by
  have hx : 0 ≤ sampleMean (fun j ↦ x j ^ 2) :=
    div_nonneg (sum_nonneg fun j _ ↦ sq_nonneg _) (by positivity)
  unfold contrastLoss
  positivity

theorem contrastLoss_bound (hm : 0 < m) (hc : 0 < c) (hq : ∀ j, c ≤ q j)
    (x : Fin m → ℝ) (y r : ℝ) :
    (|r| + weightedRMS q (fun j ↦ x j - y)) ^ 2 ≤ contrastLoss c x y r := by
  have hb := weightedRMS_upper hc hq (fun j ↦ x j - y)
  have hn : 0 ≤ weightedRMS q (fun j ↦ x j - y) := sqrt_nonneg _
  have hs := pow_le_pow_left₀ hn hb 2
  have hh : 0 ≤ sampleMean (fun j ↦ (x j - y) ^ 2) :=
    div_nonneg (sum_nonneg fun j _ ↦ sq_nonneg _) (by positivity)
  rw [Real.sq_sqrt (div_nonneg hh hc.le)] at hs
  have hu : sampleMean (fun j ↦ (x j - y) ^ 2) ≤
      2 * sampleMean (fun j ↦ x j ^ 2) + 2 * y ^ 2 := by
    have he := sampleMean_mono (x := fun j ↦ (x j - y) ^ 2)
      (y := fun j ↦ 2 * x j ^ 2 + 2 * y ^ 2) (fun j ↦ by nlinarith [sq_nonneg (x j + y)])
    rwa [sampleMean_add, sampleMean_const_mul, sampleMean_const hm] at he
  have ht := hs.trans (div_le_div_of_nonneg_right hu hc.le)
  unfold contrastLoss
  simp only [div_eq_mul_inv] at ht ⊢
  nlinarith only [ht, sq_abs r, sq_nonneg (|r| - weightedRMS q (fun j ↦ x j - y))]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Fin m → ℝ} {Y Z : Ω → ℝ} {R : ℝ}

/-- The same second-moment bound may be used for each coordinate. No
joint independence or fixed dimension is assumed. -/
theorem expected_contrastLoss (hm : 0 < m) (hc : 0 < c)
    (hx : ∀ j, MemLp (fun ω ↦ X ω j) 2 μ) (hy : MemLp Y 2 μ) (hz : MemLp Z 2 μ)
    (hX : ∀ j, (∫ ω, X ω j ^ 2 ∂μ) ≤ R) (hY : (∫ ω, Y ω ^ 2 ∂μ) ≤ R)
    (hZ : (∫ ω, Z ω ^ 2 ∂μ) ≤ R) :
    Integrable (fun ω ↦ contrastLoss c (X ω) (Y ω) (Z ω)) μ ∧
      (∫ ω, contrastLoss c (X ω) (Y ω) (Z ω) ∂μ) ≤ (2 + 8 / c) * R := by
  have hi (j) := (hx j).integrable_sq
  have hu := integrable_sampleMean (X := fun ω j ↦ X ω j ^ 2) hi
  have hv : Integrable (fun ω ↦ sampleMean (fun j ↦ X ω j ^ 2) + Y ω ^ 2) μ :=
    hu.add hy.integrable_sq
  unfold contrastLoss
  refine ⟨(hz.integrable_sq.const_mul _).add (hv.const_mul _),?_⟩
  rw [integral_add (hz.integrable_sq.const_mul _) (hv.const_mul _),
    integral_const_mul, integral_const_mul, integral_add hu hy.integrable_sq,
    integral_sampleMean (X := fun ω j ↦ X ω j ^ 2) hi]
  have h₁ := (sampleMean_mono hX).trans_eq (sampleMean_const hm R)
  exact (add_le_add (mul_le_mul_of_nonneg_left hZ (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add h₁ hY) (by positivity))).trans_eq (by ring)

end TMO
