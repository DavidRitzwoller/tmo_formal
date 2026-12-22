/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Signs.CrossSigns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Four sign choices for a two by two cross block
-/

@[expose] public section
open MeasureTheory Matrix Real Finset
open ELU
namespace TMO

def twoSign (a i : Fin 2) : ℝ := if a = 0 ∨ i = 0 then 1 else -1

def entrySign (p k : Fin 2 × Fin 2) := twoSign p.1 k.1 * twoSign p.2 k.2

theorem twoSign_sq (a i : Fin 2) : twoSign a i ^ 2 = 1 := by
  unfold twoSign
  split <;> norm_num

theorem entrySign_orthogonal : OrthogonalSigns entrySign := by
  refine ⟨fun p k ↦ ?_, ?_⟩
  · rw [entrySign, mul_pow, twoSign_sq, twoSign_sq, mul_one]
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [Fintype.sum_prod_type]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fin.sum_univ_two, entrySign, twoSign]

def signedTwo (R : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 × Fin 2) :=
  signCross (twoSign p.1) (twoSign p.2) R

noncomputable def crossPiece (R : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 2 × Fin 2) :=
  Matrix.single k.1 k.2 (R k.1 k.2)

variable {R T : Matrix (Fin 2) (Fin 2) ℝ} {b : Fin 2 × Fin 2 → ℝ} {e t : ℝ}

theorem CrossRay.signedBlocks (h : CrossRay 1 1 R t) (hb : ∀ k, |R k.1 k.2| ≤ b k) :
    SignedBlocks 1 1 t entrySign (signedTwo R) (crossPiece R) b := by
  refine ⟨fun p ↦ ?_, fun p ↦ h.sign (twoSign_sq _) (twoSign_sq _),
    fun k ↦ h.single _ _, fun k ↦
      (single_euclideanBound _ _ _).mono (abs_nonneg _) (hb k)⟩
  rw [cross_entry_sum (signedTwo R p)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [crossPiece, Matrix.smul_single, smul_eq_mul]
  congr 1
  simp only [entrySign, signedTwo, signCross, Matrix.of_apply]
  ring

theorem signedTwo_difference (h : ∀ i j, |R i j - T i j| ≤ e) (p : Fin 2 × Fin 2) :
    EuclideanBound (signedTwo R p - signedTwo T p) (4 * e) := by
  have hd (i j) : |(signedTwo R p - signedTwo T p) i j| ≤ e := by
    have hh (a i) : |twoSign a i| = 1 := by
      rw [← sqrt_sq_eq_abs, twoSign_sq, sqrt_one]
    simp only [signedTwo, Matrix.sub_apply, signCross, Matrix.of_apply, ← sub_mul, ← mul_sub,
      abs_mul, hh, one_mul, mul_one]
    exact h i j
  refine (crossSize_bound _).mono (crossSize_nonneg _) ?_
  simpa using crossSize_of_entry hd

end TMO
