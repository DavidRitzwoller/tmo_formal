/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.QuadPartition
public import ELU.Algebra.FiniteSums.CrossSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completions of a cross edge outside the distinct unsupported pairs

Fix the first and third labels, which must be distinct. Five other
equalities and two support conditions can exclude a completion.
-/

@[expose] public section
open Finset
open ELU
namespace TMO

variable {I : Type*} {s : ℕ}

/-- Four distinct labels, with both designated within-pair entries zero. -/
def disjointZeros (a : I → I → ℝ) (i j k l : I) : Prop :=
  fourDistinct i j k l ∧ a i j = 0 ∧ a k l = 0

open scoped Classical in
/-- Indicator of the complement, including all repeated labels. -/
noncomputable def excludedPair (a : I → I → ℝ) (i j k l : I) : ℝ :=
  if disjointZeros a i j k l then 0 else 1

theorem excludedPair_nonneg (a : I → I → ℝ) (i j k l : I) :
    0 ≤ excludedPair a i j k l := by
  unfold excludedPair
  split <;> norm_num

theorem excludedPair_left {a : I → I → ℝ} (ha : ∀ i j, a i j = a j i) (i j k l : I) :
    excludedPair a j i k l = excludedPair a i j k l := by
  have ht : disjointZeros a j i k l ↔ disjointZeros a i j k l := by
    unfold disjointZeros fourDistinct
    rw [ha j i]
    grind
  unfold excludedPair
  split_ifs <;> grind

theorem excludedPair_right {a : I → I → ℝ} (ha : ∀ i j, a i j = a j i) (i j k l : I) :
    excludedPair a i j l k = excludedPair a i j k l := by
  have ht : disjointZeros a i j l k ↔ disjointZeros a i j k l := by
    unfold disjointZeros fourDistinct
    rw [ha l k]
    grind
  unfold excludedPair
  split_ifs <;> grind

variable [DecidableEq I]

/-- Indicator of equality of two labels. -/
noncomputable def sameLabel (i j : I) : ℝ := if i = j then 1 else 0

theorem sameLabel_nonneg (i j : I) : 0 ≤ sameLabel i j := by
  unfold sameLabel
  split <;> norm_num

theorem excludedPair_le (a : I → I → ℝ) {i k : I} (hik : i ≠ k) (j l : I) :
    excludedPair a i j k l ≤ sameLabel i j + sameLabel k l + sameLabel i l +
      sameLabel k j + sameLabel j l + entrySupport (a i j) + entrySupport (a k l) := by
  have h1 := sameLabel_nonneg i j
  have h2 := sameLabel_nonneg k l
  have h3 := sameLabel_nonneg i l
  have h4 := sameLabel_nonneg k j
  have h5 := sameLabel_nonneg j l
  have h6 := entrySupport_nonneg (a i j)
  have h7 := entrySupport_nonneg (a k l)
  unfold excludedPair
  split
  · positivity
  rename_i h
  have hh : i = j ∨ k = l ∨ i = l ∨ k = j ∨ j = l ∨ a i j ≠ 0 ∨ a k l ≠ 0 := by
    unfold disjointZeros fourDistinct at h
    grind
  rcases hh with h|h|h|h|h|h|h
  · linarith [show sameLabel i j = 1 by simp [sameLabel, h]]
  · linarith [show sameLabel k l = 1 by simp [sameLabel, h]]
  · linarith [show sameLabel i l = 1 by simp [sameLabel, h]]
  · linarith [show sameLabel k j = 1 by simp [sameLabel, h]]
  · linarith [show sameLabel j l = 1 by simp [sameLabel, h]]
  · linarith [show entrySupport (a i j) = 1 by simp [entrySupport, h]]
  · linarith [show entrySupport (a k l) = 1 by simp [entrySupport, h]]

variable [Fintype I]

theorem sum_sameLabel (i : I) : (∑ j, sameLabel i j) = 1 := by
  simp [sameLabel]

theorem excluded_completion_count (a : I → I → ℝ)
    (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s) {i k : I} (hik : i ≠ k) :
    (∑ j, ∑ l, excludedPair a i j k l) ≤
      5 * Fintype.card I + 2 * Fintype.card I * (s + 1 : ℝ) := by
  refine (sum_le_sum fun j _ ↦ sum_le_sum fun l _ ↦ excludedPair_le a hik j l).trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    sum_sameLabel]
  have hi := mul_le_mul_of_nonneg_left (sum_entrySupport (a i) i (hs i))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  have hk := mul_le_mul_of_nonneg_left (sum_entrySupport (a k) k (hs k))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  linarith only [hi,hk]

end TMO
