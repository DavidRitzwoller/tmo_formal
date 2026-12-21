import TMO.Shared.PairSums.SparseTriple

open TMO
open ELU Finset

-- Diagonal support only. Among triples with fixed first index i, at most
-- three times the number of indices have a repeated value.
example {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    (∑ k : I, ∑ l : I, if k = l ∨ i = k ∨ i = l then (1 : ℝ) else 0) ≤
      3 * Fintype.card I := by
  let a (k l : I) : ℝ := if k = l then 1 else 0
  let f (k l : I) : ℝ := if k = l ∨ i = k ∨ i = l then 1 else 0
  have hs (k : I) : #{l | l ≠ k ∧ a k l ≠ 0} ≤ 0 := by
    simp [a, eq_comm]
  have ht := sparse_triple_row (D := 0) (B := 1) (e := 1) (Q := 1) (P := 0)
    a i (fun _ ↦ 0) f hs (fun k l ↦ by simp [a,eq_comm]) (by simp)
    zero_le_one zero_le_one zero_le_one le_rfl
    (by intro k l _; unfold f; split <;> norm_num)
    (by intro k l _ _; unfold f; split <;> norm_num)
    (by intro k l h1 h2 h3; simp [a] at h1 h2 h3; simp [f,h1,h2,h3])
  have he (k l : I) : |f k l| = f k l := by unfold f; split <;> simp
  simp only [he, Nat.cast_zero, zero_add, mul_zero, mul_one, one_mul, add_zero] at ht
  exact ht.trans_eq (by ring)
