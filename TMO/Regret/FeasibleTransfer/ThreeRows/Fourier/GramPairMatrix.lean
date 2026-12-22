/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.QuadraticForm
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic matrix of two products on four coordinates
-/

@[expose] public section
open Matrix Finset
open ELU
namespace TMO

/-- The symmetric matrix with weights on edges 01 and 23.
The quadratic form counts each edge twice. -/
noncomputable def gramPairMatrix (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 then a
    else if i = 2 ∧ j = 3 ∨ i = 3 ∧ j = 2 then b else 0

theorem gramPairMatrix_hermitian (a b : ℝ) : (gramPairMatrix a b).IsHermitian := by
  ext i j
  simp only [gramPairMatrix, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
  grind

theorem gramPairMatrix_bound {a b p : ℝ} (ha : |a| ≤ p) (hb : |b| ≤ p)
    (i j : Fin 4) : |gramPairMatrix a b i j| ≤ p := by
  rw [gramPairMatrix, Matrix.of_apply]
  split_ifs
  · exact ha
  · exact hb
  · rw [abs_zero]
    exact (abs_nonneg _).trans ha

theorem gramPairMatrix_value (a b : ℝ) (z : Fin 4 → ℝ) :
    quadraticValue (gramPairMatrix a b) z =
      2 * a * (z 0 * z 1) + 2 * b * (z 2 * z 3) := by
  norm_num [quadraticValue, gramPairMatrix, Fin.sum_univ_four]
  ring

/-- Trace expression giving half the variance of the quadratic form. -/
theorem gramPairMatrix_trace {S : Matrix (Fin 4) (Fin 4) ℝ} (hs : S.IsHermitian) (a b : ℝ) :
    let A := gramPairMatrix a b
    (S * A * S * A).trace =
      2 * a ^ 2 * (S 0 0 * S 1 1 + S 0 1 ^ 2) +
      2 * b ^ 2 * (S 2 2 * S 3 3 + S 2 3 ^ 2) +
      4 * a * b * (S 0 2 * S 1 3 + S 0 3 * S 1 2) := by
  dsimp only
  have h (i j : Fin 4) : S j i = S i j := hs.apply i j
  rw [Matrix.mul_assoc (S * gramPairMatrix a b)]
  norm_num [Matrix.trace, Matrix.mul_apply, gramPairMatrix, Fin.sum_univ_four,
    h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]
  ring

end TMO
