/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.PairSums.QuadInteraction
public import TMO.Regret.FeasibleTransfer.FourRows.Rectangles.PairIncrement
import Mathlib.Tactic.Ring

/-!
# The distinct positions in the envelope of a cross block
-/

@[expose] public section
open Matrix Real
open ELU
namespace TMO

theorem crossSize_two (U : PairMatrix) :
    crossSize U = quadCross (fun i j ↦ |U i j|) 0 1 0 1 := by
  simp only [crossSize, Fintype.sum_prod_type, Fin.sum_univ_two, quadCross]

theorem crossEnvelope_interaction (U : PairMatrix) {e : ℝ} (he : 0 ≤ e) :
    crossInteraction (crossEnvelope U e) =
      crossInteraction U + 6 * crossSize U * e + 12 * e ^ 2 := by
  rw [crossInteraction_two, crossInteraction_two, crossSize_two]
  have h : (fun i j ↦ |crossEnvelope U e i j|) = fun i j ↦ |U i j| + e := by
    funext i j
    exact abs_of_nonneg (add_nonneg (abs_nonneg _) he)
  rw [h, quadInteraction_shift]

end TMO
