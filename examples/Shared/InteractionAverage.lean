import TMO.Shared.PairSums.InteractionAverage
import ELU.Algebra.FiniteSums.QuadCancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open TMO
open ELU Finset Matrix

-- The observed cross entries may depend on all four row labels.
-- Only an entrywise error bound and the original row sums are needed.
example {I : Type*} [Fintype I] [Nonempty I] (w : I → I → ℝ) {B t : ℝ}
    (R : I → I → I → I → Matrix (Fin 2) (Fin 2) ℝ)
    (hs : ∀ i j, w i j = w j i) (ht : 0 ≤ t)
    (hr : ∀ i, (∑ k, |w i k|) ≤ Fintype.card I * B)
    (he : ∀ i j k l u v, |R i j k l u v - w (![i, j] u) (![k, l] v)| ≤ t) :
    quadAverage (fun i j k l ↦ crossInteraction (R i j k l)) ≤ 12 * (B + t) ^ 2 := by
  let g := fun i k ↦ |w i k| + t
  have h0 (i k) : 0 ≤ g i k := add_nonneg (abs_nonneg _) ht
  have h1 (i k) : g i k = g k i := by unfold g; rw [hs i k]
  have h2 (i) : (∑ k, g i k) ≤ Fintype.card I * (B + t) := by
    simp only [g, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_add]
    exact add_le_add (hr i) le_rfl
  refine (le_abs_self _).trans ((abs_quadAverage_le ?_).trans (quadAverage_interaction h0 h1 h2))
  intro i j k l
  rw [abs_of_nonneg (crossInteraction_nonneg _)]
  apply crossInteraction_le_quad
  intro u v
  have hu := abs_sub_le (R i j k l u v) (w (![i, j] u) (![k, l] v)) 0
  rw [sub_zero, sub_zero] at hu
  exact hu.trans ((add_le_add (he i j k l u v) le_rfl).trans_eq (add_comm _ _))
