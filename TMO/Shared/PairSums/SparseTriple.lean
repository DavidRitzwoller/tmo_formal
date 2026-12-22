/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.CrossSupport
public import ELU.Algebra.FiniteSums.SharedPairSum
public import ELU.Algebra.FiniteSums.SparseWeights
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Triple sums separated by support
-/

@[expose] public section
open Finset
open ELU
namespace TMO

variable {I : Type*} [Fintype I] [DecidableEq I] {s : ℕ} {D B e Q P : ℝ}

/-- Supported second edge, unsupported second edge with a supported
cross entry, and the three missing edges. -/
theorem sparse_triple_row (a : I → I → ℝ) (i : I) (w : I → ℝ) (f : I → I → ℝ)
    (hs : ∀ k, #{l | l ≠ k ∧ a k l ≠ 0} ≤ s) (ha : ∀ k l, a k l = a l k)
    (hw : (∑ k, w k ^ 2) ≤ D) (he : 0 ≤ e) (hb : 0 ≤ B) (hq : 0 ≤ Q) (hp : 0 ≤ P)
    (h1 : ∀ k l, a k l ≠ 0 → |f k l| ≤ B * (w k ^ 2 + w l ^ 2 + e))
    (h2 : ∀ k l, a k l = 0 → (a i k ≠ 0 ∨ a i l ≠ 0) → |f k l| ≤ Q)
    (h3 : ∀ k l, a k l = 0 → a i k = 0 → a i l = 0 → |f k l| ≤ P) :
    (∑ k, ∑ l, |f k l|) ≤ B * ((2 * D + Fintype.card I * e) * (s + 1 : ℝ)) +
      Q * (2 * Fintype.card I * (s + 1 : ℝ)) + (Fintype.card I : ℝ) ^ 2 * P := by
  have h (k l : I) : |f k l| ≤
      B * ((w k ^ 2 + w l ^ 2 + e) * entrySupport (a k l)) +
        Q * (entrySupport (a i k) + entrySupport (a i l)) + P := by
    by_cases hh : a k l = 0
    · simp only [entrySupport, ite_eq_left hh, mul_zero, zero_add]
      by_cases hu : a i k = 0
      · rw [ite_eq_left hu, zero_add]
        by_cases hv : a i l = 0
        · rw [ite_eq_left hv, mul_zero, zero_add]
          exact h3 k l hh hu hv
        rw [ite_eq_right hv, mul_one]
        exact (h2 k l hh (.inr hv)).trans (le_add_of_nonneg_right hp)
      rw [ite_eq_right hu, mul_add, mul_one]
      exact (h2 k l hh (.inl hu)).trans
        (le_add_of_le_of_nonneg (le_add_of_nonneg_right
          (mul_nonneg hq (entrySupport_nonneg _))) hp)
    rw [show entrySupport (a k l) = 1 by simp [entrySupport,hh], mul_one]
    exact (h1 k l hh).trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right
      (mul_nonneg hq (add_nonneg (entrySupport_nonneg _) (entrySupport_nonneg _)))) hp)
  refine (sum_le_sum fun k _ ↦ sum_le_sum fun l _ ↦ h k l).trans ?_
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [sq (Fintype.card I : ℝ), mul_assoc (Fintype.card I : ℝ)]
  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (sparse_edge_weight a w hs ha hw he) hb)
    (mul_le_mul_of_nonneg_left ?_ hq)) le_rfl
  have ht := mul_le_mul_of_nonneg_left (sum_entrySupport _ i (hs i))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  linarith only [ht]

omit [DecidableEq I] in
/-- Bound both possible diagonal positions by twice the first one. -/
theorem quadPart_diagonal_le (f : I → I → I → I → ℝ)
    (hf : ∀ i j k l, f i j k l = f k l i j) :
    |quadPart (fun i j k l ↦ i = j ∨ k = l) f| ≤
      2 * (∑ i, ∑ k, ∑ l, |f i i k l|) / (Fintype.card I : ℝ) ^ 4 := by
  classical
  let g (i j k l : I) := if j = i then |f i j k l| else 0
  have he : quadAverage g =
      (∑ i, ∑ k, ∑ l, |f i i k l|) / (Fintype.card I : ℝ) ^ 4 := by
    simp only [quadAverage, g, ← ite_sum_zero, sum_ite_eq', mem_univ, ite_true]
  unfold quadPart
  refine (abs_quadAverage_le (g := fun i j k l ↦ g i j k l + g k l i j) ?_).trans_eq ?_
  · intro i j k l
    unfold g
    rw [hf k l i j]
    split_ifs <;> simp_all [abs_nonneg]
    grind
  rw [quadAverage_add, quadAverage_swap_pairs g, he, ← two_mul, mul_div_assoc]

theorem quadPart_diagonal_bound (a w : I → I → ℝ) (f : I → I → I → I → ℝ)
    (hs : ∀ k, #{l | l ≠ k ∧ a k l ≠ 0} ≤ s) (ha : ∀ k l, a k l = a l k)
    (hf : ∀ i j k l, f i j k l = f k l i j)
    (hw : ∀ i, (∑ k, w i k ^ 2) ≤ D) (he : 0 ≤ e) (hb : 0 ≤ B) (hq : 0 ≤ Q) (hp : 0 ≤ P)
    (h1 : ∀ i k l, a k l ≠ 0 → |f i i k l| ≤ B * (w i k ^ 2 + w i l ^ 2 + e))
    (h2 : ∀ i k l, a k l = 0 → (a i k ≠ 0 ∨ a i l ≠ 0) → |f i i k l| ≤ Q)
    (h3 : ∀ i k l, a k l = 0 → a i k = 0 → a i l = 0 → |f i i k l| ≤ P) :
    |quadPart (fun i j k l ↦ i = j ∨ k = l) f| ≤
      2 * (Fintype.card I * (B * ((2 * D + Fintype.card I * e) * (s + 1 : ℝ)) +
        Q * (2 * Fintype.card I * (s + 1 : ℝ)) + (Fintype.card I : ℝ) ^ 2 * P)) /
          (Fintype.card I : ℝ) ^ 4 := by
  have ht := sum_le_sum (s := univ) fun i _ ↦ sparse_triple_row a i (w i) (f i i)
    hs ha (hw i) he hb hq hp (h1 i) (h2 i) (h3 i)
  rw [sum_const, card_univ, nsmul_eq_mul] at ht
  exact (quadPart_diagonal_le f hf).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity))

end TMO
