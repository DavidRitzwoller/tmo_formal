/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Model.Estimator
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Gaussian mean model

We use the observed data space itself as the probability space. The common
mean is allowed to depend on the outcome. The constants in the two quadratic
form comparisons and in the balance condition are fixed across an array.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace TMO

/-- The constants shared across sample sizes and laws. Taking the smaller
lower bound and the larger upper bound permits a common pair of constants. -/
structure Bounds where
  c : ℝ
  C : ℝ
  lower : 0 < c
  upper : 0 < C

/-- A covariance factor satisfying unit diagonal and uniform conditioning.
The quadratic form bounds are required for all real vectors. -/
structure Correlation (b : Bounds) (m : ℕ) where
  mat : Matrix (Fin m) (Fin m) ℝ
  psd : mat.PosSemidef
  diagonal : ∀ i, mat i i = 1
  lower : ∀ x : Fin m → ℝ, b.c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ k, x i * mat i k * x k
  upper : ∀ x : Fin m → ℝ, (∑ i, ∑ k, x i * mat i k * x k) ≤ b.C * (∑ i, x i ^ 2)

/-- Proportional Gaussian law in the intercept-only model, with sparsity and
balance. No values of the unknown outcome means are fixed. -/
structure Model (b : Bounds) (n d s : ℕ) where
  P : Measure (Data n d)
  gaussian : IsGaussian P
  mean : Fin (d + 1) → ℝ
  mean_eq : ∀ j i, (∫ Y, Y j i ∂P) = mean j
  units : Correlation b n
  outcomes : Correlation b (d + 1)
  proportional : ∀ j j' i i',
    cov[fun Y ↦ Y j i, fun Y ↦ Y j' i'; P] = units.mat i i' * outcomes.mat j j'
  sparsity_pos : 1 ≤ s
  sparsity_lt : s < n - 1
  sparse : ∀ i, #{k | k ≠ i ∧ units.mat i k ≠ 0} ≤ s
  balance : ∀ i, (∑ k, |units.mat i k|) / (n : ℝ) ≤
    b.C * ((∑ k, ∑ l, units.mat k l) / (n : ℝ) ^ 2)

attribute [instance] Model.gaussian

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- The covariance expression for the target in Section 4. -/
noncomputable def Model.V : ℝ := (∑ i, ∑ k, M.units.mat i k) / (n : ℝ) ^ 2

/-- The Frobenius scale uses the full auxiliary block before regression. -/
noncomputable def Model.v₀ : ℝ :=
  (∑ j : Fin d, ∑ k : Fin d, M.outcomes.mat j.succ k.succ ^ 2) / (d : ℝ) ^ 2

/-- Sparsity forces at least three units. -/
theorem Model.three_le (M : Model b n d s) : 3 ≤ n := by
  have := M.sparsity_pos
  have := M.sparsity_lt
  omega

/-- The target is bounded on both sides by the spectral constants divided by n. -/
theorem Model.target_bounds : b.c / n ≤ M.V ∧ M.V ≤ b.C / n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) M.three_le)
  have hl := M.units.lower (fun _ ↦ 1)
  have hu := M.units.upper (fun _ ↦ 1)
  simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul] at hl hu
  unfold Model.V
  constructor <;> field_simp
  · exact hl
  · rwa [mul_comm (n : ℝ)]

/-- Relative errors are normalized by a strictly positive variance. -/
theorem Model.target_pos : 0 < M.V := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) M.three_le
  exact lt_of_lt_of_le (div_pos b.lower (by positivity)) M.target_bounds.1

/-- Each observed coordinate has a Gaussian law. -/
theorem Model.gaussian_entry (j : Fin (d + 1)) (i : Fin n) :
    HasGaussianLaw (fun Y ↦ Y j i) M.P :=
  let col : Data n d →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.proj j
  let entry : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  (IsGaussian.hasGaussianLaw_id (μ := M.P)).map (entry.comp col)

end TMO
