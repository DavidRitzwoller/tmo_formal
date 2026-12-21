import TMO.Regret.FeasibleTransfer.FourRows.Rectangles.PairRectangleRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open TMO
open ELU

-- If both within-pair correlations vanish and at most one cross entry survives,
-- the coefficient of the linear displacement is zero in every dimension.
example {a t e : ℝ} {d : ℕ} {U : PairMatrix} (s : PairScale a t e) (hd : 1 ≤ d)
    (hq : crossSize U ≤ 4) (he : e ≤ 1) (hi : crossInteraction U = 0) :
    pairRectangleBound a t d 0 e U ≤
      pairRectangleFactor a t * d * (crossSize U * e ^ 2 + e ^ 3) := by
  refine (pairRectangleBound_le s hd le_rfl hq he).trans_eq ?_
  rw [hi]
  ring
