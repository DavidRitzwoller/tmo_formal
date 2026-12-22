/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.QuadCancellation
public import ELU.Algebra.FiniteSums.QuadCross
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancellation of four terms depending only on a pair of positions
-/

@[expose] public section
open Finset
open ELU
namespace TMO

variable {I : Type*}

/-- The four functions may depend on different positions. -/
noncomputable def positionalSum (f : Fin 2 × Fin 2 → I → I → ℝ) (i j k l : I) :=
  ∑ p : Fin 2 × Fin 2, f p (![i,j] p.1) (![k,l] p.2)

theorem positionalSum_abs {f : Fin 2 × Fin 2 → I → I → ℝ} {w : I → I → ℝ}
    (h : ∀ p i k, |f p i k| ≤ w i k) (i j k l : I) :
    |positionalSum f i j k l| ≤ quadCross w i j k l := by
  rw [quadCross_eq]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ ↦ h p _ _)

theorem positionalSum_uniform {f : Fin 2 × Fin 2 → I → I → ℝ} {c : ℝ}
    (h : ∀ p i k, |f p i k| ≤ c) (i j k l : I) : |positionalSum f i j k l| ≤ 4 * c :=
  (positionalSum_abs (w := fun _ _ ↦ c) h i j k l).trans_eq (by unfold quadCross; ring)

variable [Fintype I]

theorem quadAverage_positional {v : I → ℝ} (hv : ∑ i, v i = 0)
    (f : Fin 2 × Fin 2 → I → I → ℝ) :
    quadAverage (fun i j k l ↦ v i * v j * (v k * v l) * positionalSum f i j k l) = 0 := by
  simp only [positionalSum, Finset.mul_sum]
  rw [quadAverage_sum]
  exact sum_eq_zero fun p _ ↦ quadAverage_free_right hv p.2
    (fun i j k ↦ f p (![i,j] p.1) k)

theorem quadAverage_mono {f g : I → I → I → I → ℝ} (h : ∀ i j k l, f i j k l ≤ g i j k l) :
    quadAverage f ≤ quadAverage g := by
  unfold quadAverage
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
    sum_le_sum fun k _ ↦ sum_le_sum fun l _ ↦ h i j k l) (by positivity)

end TMO
