/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.GramPairMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower bounds for the trace of a pair of products
-/

@[expose] public section
open Matrix
open ELU
namespace TMO

/-- The two first coordinates of the pairs can be identical. Only the
indicated off-diagonal entries and the diagonal are needed. -/
structure GramPairGeometry (S : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  hermitian : S.IsHermitian
  diag : ∀ i, 15 / 16 ≤ S i i
  common : |S 0 2| ≤ 2
  outer : |S 1 3| ≤ 1 / 16
  first : |S 0 3| ≤ 1 / 16
  second : |S 1 2| ≤ 1 / 16

variable {S : Matrix (Fin 4) (Fin 4) ℝ}

theorem GramPairGeometry.cross (h : GramPairGeometry S) :
    |S 0 2 * S 1 3 + S 0 3 * S 1 2| ≤ 1 / 4 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul h.common h.outer (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul h.first h.second (abs_nonneg _) (by norm_num)
  linarith

theorem GramPairGeometry.lower (h : GramPairGeometry S) (a b : ℝ) :
    let A := gramPairMatrix a b
    a ^ 2 + b ^ 2 ≤ (S * A * S * A).trace := by
  dsimp only
  rw [gramPairMatrix_trace h.hermitian]
  have hu (i j : Fin 4) : 3 / 4 ≤ S i i * S j j + S i j ^ 2 := by
    have h1 := mul_le_mul (h.diag i) (h.diag j) (by norm_num)
      (show 0 ≤ S i i by linarith [h.diag i])
    linarith [sq_nonneg (S i j)]
  have h2 : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
  have h3 := mul_le_mul h2 h.cross (abs_nonneg _) (by positivity)
  rw [← abs_mul, abs_le] at h3
  linarith only [mul_le_mul_of_nonneg_left (hu 0 1) (sq_nonneg a),
    mul_le_mul_of_nonneg_left (hu 2 3) (sq_nonneg b), h3.1]

end TMO
