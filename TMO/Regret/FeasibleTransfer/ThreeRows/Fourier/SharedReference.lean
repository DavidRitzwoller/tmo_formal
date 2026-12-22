/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.GramSign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The common row of two products
-/

@[expose] public section
open Matrix Real
open ELU
namespace TMO

/-- The first and third observations coincide at the reference. -/
def sharedTuple : Fin 4 → Fin 3 := ![0,1,0,2]

noncomputable def sharedReference : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix sharedTuple sharedTuple

theorem sharedReference_gram : GramReference sharedReference :=
  ⟨PosSemidef.one.submatrix sharedTuple, fun i ↦ by simp [sharedReference],
    by norm_num [sharedReference, sharedTuple, Matrix.one_apply],
    by norm_num [sharedReference, sharedTuple, Matrix.one_apply],
    by norm_num [sharedReference, sharedTuple, Matrix.one_apply]⟩

theorem sharedReference_identity : InCovBall sharedReference 1 1 := by
  refine ⟨PosSemidef.one, fun i j ↦ ?_⟩
  simp only [sharedReference, submatrix_apply, Matrix.one_apply]
  split_ifs <;> norm_num

def sharedSigns (a b : ℝ) : Fin 4 → ℝ := ![1,a,1,b]

theorem sharedSigns_sq {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (i : Fin 4) :
    sharedSigns a b i ^ 2 = 1 := by
  fin_cases i <;> simp [sharedSigns, ha, hb]

theorem sharedSigns_preserve {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    signCov (sharedSigns a b) sharedReference = sharedReference := by
  ext i j
  rw [signCov_apply, sharedReference, submatrix_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num [sharedSigns, sharedTuple, ← sq, ha, hb]

variable {H : Matrix (Fin 4) (Fin 4) ℝ} {z : ℝ}

/-- The diagonal disappears in a mixed difference of row covariances. -/
structure SharedMixed (H : Matrix (Fin 4) (Fin 4) ℝ) (z : ℝ) : Prop where
  diag : ∀ i, H i i = 0
  left : H 0 2 = z
  right : H 2 0 = z

theorem SharedMixed.sum (h : SharedMixed H z) :
    signCov (sharedSigns 1 1) H + signCov (sharedSigns (-1) 1) H +
      signCov (sharedSigns 1 (-1)) H + signCov (sharedSigns (-1) (-1)) H =
        (4 * z) • (sharedReference - 1) := by
  ext i j
  simp only [Matrix.add_apply, signCov_apply, Matrix.smul_apply, Matrix.sub_apply,
    sharedReference, submatrix_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [sharedSigns, sharedTuple, h.diag, h.left, h.right] <;> ring

theorem SharedMixed.average (h : SharedMixed H z)
    (L : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℝ) {x E : ℝ}
    (hh : ∀ a b : ℝ, a ^ 2 = 1 → b ^ 2 = 1 →
      |x - L (signCov (sharedSigns a b) H)| ≤ E) :
    |x - z * L (sharedReference - 1)| ≤ E := by
  have hs := congrArg L h.sum
  simp only [map_add, map_smul, smul_eq_mul] at hs
  have hp : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hn : (-1 : ℝ) ^ 2 = 1 := by norm_num
  obtain ⟨h1,h2⟩ := abs_le.mp (hh 1 1 hp hp)
  obtain ⟨h3,h4⟩ := abs_le.mp (hh (-1) 1 hn hp)
  obtain ⟨h5,h6⟩ := abs_le.mp (hh 1 (-1) hp hn)
  obtain ⟨h7,h8⟩ := abs_le.mp (hh (-1) (-1) hn hn)
  exact abs_le.mpr ⟨by linarith only [hs,h1,h3,h5,h7], by linarith only [hs,h2,h4,h6,h8]⟩

end TMO
