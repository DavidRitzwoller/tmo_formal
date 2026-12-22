/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.QuadCross
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.CrossEntries
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Products of distinct positions in a two by two cross block
-/

@[expose] public section
open Matrix Finset
open ELU
namespace TMO

variable {I : Type*} {w : I → I → ℝ}

/-- The six unordered products, each counted in both orders. -/
noncomputable def quadInteraction (w : I → I → ℝ) (i j k l : I) : ℝ :=
  2 * ((w i k * w i l + w j k * w j l) + (w i k * w j k + w i l * w j l) +
    (w i k * w j l + w i l * w j k))

theorem quadInteraction_nonneg (hw : ∀ i j, 0 ≤ w i j) (i j k l : I) :
    0 ≤ quadInteraction w i j k l := by
  have := hw i k
  have := hw i l
  have := hw j k
  have := hw j l
  unfold quadInteraction
  positivity

theorem quadInteraction_shift (w : I → I → ℝ) (t : ℝ) (i j k l : I) :
    quadInteraction (fun u v ↦ w u v + t) i j k l =
      quadInteraction w i j k l + 6 * quadCross w i j k l * t + 12 * t ^ 2 := by
  unfold quadInteraction quadCross
  ring

theorem crossInteraction_two (R : Matrix (Fin 2) (Fin 2) ℝ) :
    crossInteraction R =
      quadInteraction (fun u v ↦ |R u v|) 0 1 0 1 := by
  simp only [crossInteraction, crossSize, Fintype.sum_prod_type, Fin.sum_univ_two,
    quadInteraction]
  ring

theorem crossInteraction_le_quad {R : Matrix (Fin 2) (Fin 2) ℝ} {i j k l : I}
    (he : ∀ u v, |R u v| ≤ w (![i, j] u) (![k, l] v)) :
    crossInteraction R ≤ quadInteraction w i j k l := by
  have h1 : |R 0 0| ≤ w i k := he 0 0
  have h2 : |R 0 1| ≤ w i l := he 0 1
  have h3 : |R 1 0| ≤ w j k := he 1 0
  have h4 : |R 1 1| ≤ w j l := he 1 1
  have := (abs_nonneg _).trans h1
  have := (abs_nonneg _).trans h2
  have := (abs_nonneg _).trans h3
  have := (abs_nonneg _).trans h4
  rw [crossInteraction_two]
  unfold quadInteraction
  gcongr

theorem crossSize_two_sq (R : Matrix (Fin 2) (Fin 2) ℝ) :
    crossSize R ^ 2 ≤ 4 * (∑ a : Fin 2 × Fin 2, R a.1 a.2 ^ 2) := by
  have ht := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun a : Fin 2 × Fin 2 ↦ |R a.1 a.2|)
  simpa [crossSize, sq_abs] using ht

end TMO
