import TMO.Regret.FeasibleTransfer.FourRows.Sums.QuadRate
import Mathlib.Tactic.Linarith

open TMO
open ELU

-- With absolute row totals bounded by one, products from the two distinct
-- cross positions and from a within and a cross position have average O(n⁻²).
example {I : Type*} [Fintype I] [Nonempty I] (w : I → I → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (ht : ∀ i, (∑ k, w i k) ≤ 1) :
    quadAverage (fun i j k l ↦ quadWithin w i j k l * quadCross w i j k l +
      quadInteraction w i j k l) ≤ 20 * ((Fintype.card I : ℝ)⁻¹) ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have hr (i : I) : (∑ k, w i k) ≤ Fintype.card I * (Fintype.card I : ℝ)⁻¹ := by
    rw [mul_inv_cancel₀ hn.ne']
    exact ht i
  rw [quadAverage_add]
  linarith only [quadAverage_within_cross hw hs hr, quadAverage_interaction hw hs hr]
