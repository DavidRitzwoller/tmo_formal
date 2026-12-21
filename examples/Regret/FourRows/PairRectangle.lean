import TMO.Regret.FeasibleTransfer.FourRows.Rectangles.PairRectangle
import TMO.Regret.FeasibleTransfer.FourRows.Rectangles.PairEnvelope
import Mathlib.Tactic.Ring

open TMO
open ELU Real

-- At independence the envelope has twelve ordered pairs of distinct positions.
-- The bound has only cubic and quartic terms in the entrywise displacement.
example {d : ℕ} {a e t : ℝ} (he : 0 ≤ e) :
    let u := noiseSize d 2 (1 / a) 1
    pairRectangleBound a t d 0 e 0 =
      48 * marginalRemainderConstant a * u ^ 2 * e ^ 4 +
      (128 * crossConstant a t * u + 192 * insertionConstant t⁻¹) * e ^ 3 := by
  dsimp only [pairRectangleBound, pairIncrementBound, pairMarginCost]
  rw [crossEnvelope_interaction _ he]
  simp only [crossInteraction, crossSize, Matrix.zero_apply, abs_zero, zero_mul,
    Finset.sum_const_zero, noiseSize]
  ring
