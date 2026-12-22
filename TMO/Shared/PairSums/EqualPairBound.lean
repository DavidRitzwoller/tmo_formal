/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.SharedPairSum
public import ELU.Algebra.FiniteSums.SparseWeights
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Two-level estimates for a sparse row and equal off-diagonal pairs
-/

@[expose] public section
open Finset
open ELU
namespace TMO

variable {I : Type*} [Fintype I] [DecidableEq I] {s : ℕ} {C p : ℝ}

/-- Both possible orders of the second pair are included. -/
theorem quadPart_sameOffPair_bound (a : I → I → ℝ) (f : I → I → I → I → ℝ)
    (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s) (hc : 0 ≤ C) (hp : 0 ≤ p)
    (h2 : ∀ i j k l, f i j k l = f i j l k)
    (hf : ∀ i j, i ≠ j → |f i j i j| ≤ C)
    (hz : ∀ i j, i ≠ j → a i j = 0 → |f i j i j| ≤ p) :
    |quadPart sameOffPair f| ≤
      2 * (Fintype.card I * (s * C + Fintype.card I * p)) / (Fintype.card I : ℝ) ^ 4 := by
  have hr (i : I) :=
    sparse_two_level_row i (a i) (fun j ↦ f i j i j) (hs i) hc hp (hf i) (hz i)
  have he := sum_le_sum (s := univ) fun i _ ↦ hr i
  rw [sum_const, card_univ, nsmul_eq_mul] at he
  rw [quadPart_sameOffPair f h2, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (by positivity : 0 ≤ (Fintype.card I : ℝ) ^ 4)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans he) (by norm_num)) (by positivity)

end TMO
