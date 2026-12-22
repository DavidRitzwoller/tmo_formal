/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.GramPairCosine
public import ELU.Probability.Gaussian.Perturbation.Derivatives.ScoreReflection
public import ELU.Probability.Gaussian.CharacteristicFunctions.SignCovariance
import Mathlib.Tactic.Ring

/-!
# Row sign changes in a pair of Gram entries
-/

@[expose] public section
open MeasureTheory Matrix Real Finset
open ELU
namespace TMO

variable {I : Type*} {s : I → ℝ} {A B : Matrix I I ℝ} {r : ℝ}

theorem cos_gramComponent_sign {d : ℕ} (w : Fin d → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (i k : I) (u : ℝ) (x : Fin d → I → ℝ) :
    cos (u * gramComponent w i k (signRows s x)) = cos (u * gramComponent w i k x) := by
  have h (j : Fin d) : w j * (s i * x j i * (s k * x j k)) =
      s i * s k * (w j * (x j i * x j k)) := by ring
  have he : s i * s k = 1 ∨ s i * s k = -1 :=
    sq_eq_one_iff.mp (by rw [mul_pow, hs, hs, one_mul])
  simp only [gramComponent, signRows, h, ← mul_sum]
  rcases he with he | he <;> simp [he, neg_div]

theorem gramCosine_sign {d : ℕ} (w : Fin d → ℝ) {s : Fin 4 → ℝ}
    (hs : ∀ i, s i ^ 2 = 1) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    gramCosine w (signCov s S) = gramCosine w S := by
  have hx := (gaussianArray_id (Fin d) hS).rows (diagonal s)
  have he : (fun x : Fin d → Fin 4 → ℝ ↦ mixRows (diagonal s) (id x)) = signRows s := by
    funext x j i
    simp [mixRows, signRows, diagonal_apply]
  rw [he, ← signCov_eq] at hx
  rw [TMO.GaussianArray.gramCosine_eq hx (signCov_psd s hS) (measurable_signRows _) w,
    gramCosine_eq hS]
  funext u v
  simp only [cosinePair, Function.comp_apply, cos_gramComponent_sign w hs]

end TMO
