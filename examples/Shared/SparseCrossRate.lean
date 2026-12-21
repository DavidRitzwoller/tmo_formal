import TMO.Shared.PairSums.SparseCrossRate
import ELU.Algebra.FiniteSums.QuadCancellation
import Mathlib.Tactic.Linarith

open TMO
open ELU Finset

-- A centered product with a weight on the first and last labels
-- has zero mean on the full set. Restriction costs a sparse fraction.
example {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {s : ℕ} {B : ℝ}
    (a w : I → I → ℝ) (y : I → ℝ)
    (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s) (ha : ∀ i j, a i j = a j i) (hs1 : 1 ≤ s)
    (hw : ∀ i k, 0 ≤ w i k) (hB : (∑ i, ∑ k, w i k) ≤ (Fintype.card I : ℝ) ^ 2 * B)
    (hy : ∀ i, |y i| ≤ 1) (hz : ∑ i, y i = 0) :
    |quadPart (disjointZeros a) (fun i j k l ↦
      y i * y j * (y k * y l) * offWeight w i l)| ≤ 36 * B * s / Fintype.card I := by
  have hp (i j : I) : |y i * y j| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hy i)).trans (hy j)
  refine quadPart_disjoint_rate hs ha hs1 hw hB
    (quadAverage_free_right hz 1 (fun i _ l ↦ offWeight w i l)) ?_
  intro i j k l _
  rw [abs_mul, abs_of_nonneg (offWeight_nonneg hw i l)]
  refine (mul_le_of_le_one_left (offWeight_nonneg hw i l) ?_).trans ?_
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hp i j)).trans (hp k l)
  · unfold quadCross
    linarith only [offWeight_nonneg hw i k, offWeight_nonneg hw j k, offWeight_nonneg hw j l]
