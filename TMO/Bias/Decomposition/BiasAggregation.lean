/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.Decomposition.ExactBias
public import TMO.Shared.Covariance.CenteredBounds
public import ELU.Algebra.FiniteSums.RowAggregation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Aggregating the bias decomposition

Subtract a common Gaussian null tail from every oracle probability.
Its coefficient sums to zero by empirical centering. The centering
term then vanishes on null pairs, while the probability error is
weighted by absolute row sums of the centered covariance.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Finset Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- First remainder in `eq: screening decomposition`. -/
noncomputable def Model.centeringError (δ : ℝ) : ℝ :=
  (∑ i, ∑ k, (M.centeredCov i k - M.units.mat i k) * M.Q i k δ) / (n : ℝ) ^ 2

/-- Second remainder in `eq: screening decomposition`. -/
noncomputable def Model.tailError (δ : ℝ) : ℝ :=
  (∑ i, ∑ k, M.centeredCov i k * (M.oracleQ i k δ - M.Q i k δ)) / (n : ℝ) ^ 2

/-- Subtracting the Gaussian null tail commutes with averaging against
the centered covariance. -/
theorem Model.bias_decomposition (δ : ℝ) :
    M.bias δ - M.B δ - M.correction δ = M.centeringError δ + M.tailError δ := by
  have he (i k : Fin n) :
      M.centeredCov i k * M.oracleProb i k δ - M.units.mat i k =
      M.units.mat i k * (M.Q i k δ - 1) +
        (M.centeredCov i k - M.units.mat i k) * M.Q i k δ +
        M.centeredCov i k * (M.oracleQ i k δ - M.Q i k δ) +
        M.centeredCov i k * gaussianTail δ 0 M.v₀ := by
    unfold oracleQ
    ring
  rw [M.exact_bias]
  simp_rw [he]
  simp only [sum_add_distrib, ← sum_mul, M.centered_row_sum, zero_mul, sum_const_zero,
    B, centeringError, tailError]
  ring

/-- Difference of probabilities, bounded without any approximation. -/
theorem Model.Q_abs_le (i k : Fin n) (δ : ℝ) : |M.Q i k δ| ≤ 1 := by
  unfold Q gaussianTail
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
    (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

/-- The bound labeled `eq: weighted centering bound`, including the diagonal. -/
theorem Model.centeringError_le (δ : ℝ) :
    |M.centeringError δ| ≤ (2 * (2 * b.C + 1)) * ((s : ℝ) / n * M.V) := by
  have hn := M.n_pos
  have hv := M.target_pos
  have hc := b.upper
  let f := fun i k ↦ (M.centeredCov i k - M.units.mat i k) * M.Q i k δ
  have hf (i k : Fin n) : |f i k| ≤ (2 * b.C + 1) * M.V := by
    dsimp only [f]
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (M.Q_abs_le i k δ)).trans
      (M.centered_error i k)
  have hz (i k : Fin n) (h : M.units.mat i k = 0) : f i k = 0 := by
    simp [f, M.Q_null h]
  have ht := abs_double_sum_le_of_sparse (fun i k ↦ M.units.mat i k) f M.sparse hz
    (by positivity) hf
  rw [Fintype.card_fin] at ht
  have hs : 1 ≤ (s : ℝ) := by exact_mod_cast M.sparsity_pos
  rw [centeringError, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ)), div_le_iff₀ (by positivity)]
  refine ht.trans ?_
  calc
    _ ≤ (n : ℝ) * ((2 * s) * ((2 * b.C + 1) * M.V)) := by
      gcongr
      linarith
    _ = _ := by field_simp

/-- Uniform absolute row-sum control after centering. -/
theorem Model.centered_row_abs (i : Fin n) :
    (∑ k, |M.centeredCov i k|) ≤ (3 * b.C + 1) * (n * M.V) := by
  calc
    _ ≤ ∑ k, (|M.units.mat i k| + (2 * b.C + 1) * M.V) := by
      apply sum_le_sum
      intro k _
      have ht := abs_sub_le (M.centeredCov i k) (M.units.mat i k) 0
      rw [sub_zero, sub_zero] at ht
      linarith [M.centered_error i k]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [M.row_bound i]

/-- The bound labeled `eq: tail stability aggregate`, given a common
bound for the oracle approximation error. -/
theorem Model.tailError_le (δ : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i k, |M.oracleQ i k δ - M.Q i k δ| ≤ r) :
    |M.tailError δ| ≤ (3 * b.C + 1) * M.V * r := by
  have hn := M.n_pos
  have ht := abs_double_sum_mul_le_of_rows (fun i k ↦ M.centeredCov i k)
    (fun i k ↦ M.oracleQ i k δ - M.Q i k δ) M.centered_row_abs hr h
  rw [Fintype.card_fin] at ht
  rw [tailError, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ)), div_le_iff₀ (by positivity)]
  exact ht.trans_eq (by ring)

end TMO
