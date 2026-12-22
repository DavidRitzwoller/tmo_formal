/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.WeightedTriple
public import TMO.Regret.FeasibleTransfer.SharedGramTransfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Three rows in the four-coordinate reference
-/

@[expose] public section
open Matrix
open ELU
namespace TMO

theorem sharedTriple_close {I : Type*} {A : Matrix I I ℝ}
    (hs : A.IsHermitian) (hd : ∀ i, A i i = 1) (i j k : I) (u v : Fin 4) :
    |A (![i,j,i,k] u) (![i,j,i,k] v) - sharedReference u v| ≤ tripleMass A i j k := by
  have h (a b) : |A a b| = |A b a| := by
    have := hs.apply b a
    simpa only [star_trivial] using congrArg abs this
  have h0 := tripleMass_nonneg A i j k
  have h1 : |A i j| ≤ tripleMass A i j k := by
    unfold tripleMass
    linarith [abs_nonneg (A i k), abs_nonneg (A j k)]
  have h2 : |A i k| ≤ tripleMass A i j k := by
    unfold tripleMass
    linarith [abs_nonneg (A i j), abs_nonneg (A j k)]
  have h3 : |A j k| ≤ tripleMass A i j k := by
    unfold tripleMass
    linarith [abs_nonneg (A i j), abs_nonneg (A i k)]
  simp only [sharedReference, submatrix_apply, Matrix.one_apply]
  fin_cases u <;> fin_cases v <;>
    norm_num [sharedTuple, hd, h j i, h k i, h k j] <;> assumption

end TMO
