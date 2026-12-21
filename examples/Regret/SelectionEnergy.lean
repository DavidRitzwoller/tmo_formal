import TMO.Regret.SelectionComparison.SelectionEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open TMO
open MeasureTheory ProbabilityTheory Matrix Finset ELU

-- Selections on disjoint pairs are uncorrelated. If the average degree
-- exceeds the cutoff then, at confidence 9/10, centering preserves at
-- least half the expected number of entries in the variance bound.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {U : Fin n → Fin n → Set Ω} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (ha : SelectionMatrix A U) (hn : 0 < n) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hlarge : 5120 < n * p)
    (hz : ∀ i j, i ≠ j → μ.real (U i j) = p)
    (hd : ∀ i j k l, i ≠ k → i ≠ l → j ≠ k → j ≠ l → eventCov μ (U i j) (U k l) = 0)
    (hj : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → μ.real (U i j ∩ U i k) ≤ p / 640) :
    μ.real {ω | 2 * quadraticVariance (A ω) (centeringMatrix n * (centeringMatrix n)ᵀ) <
      (n : ℝ) ^ 2 * p} ≤ 1 / 10 := by
  let a : Matrix (Fin n) (Fin n) ℝ := 1
  have hf (i j) (h : a i j = 0) : i ≠ j := fun he ↦ by subst j; simp [a] at h
  have hs : ∀ i, #{k | k ≠ i ∧ a i k ≠ 0} ≤ 0 := by
    intro i
    simp [a, Matrix.one_apply, eq_comm]
  have hl (x : Fin n → ℝ) :
      1 * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * a i j * x j := by
    simp [a, Matrix.one_apply, mul_ite, ite_mul, sq]
  have hx : (0 : ℕ) + (1 : ℝ) ≤ 2 * n * (1 / (n : ℝ)) := by
    field_simp
    norm_num
  have ht := TMO.SelectionMatrix.energy_tail ha hn PosDef.one zero_lt_one hl a hs hp
    (fun i j h ↦ hz i j (hf i j h))
    (fun i j k l u v w z ↦ hd i j k l (hf i k u) (hf i l v) (hf j k w) (hf j l z))
    (ε := 1 / 10) (by constructor <;> norm_num) (K := 0) le_rfl (by positivity) hx
    (fun i j k u v w ↦ by linarith [hj i j k (hf i j u) (hf i k v) (hf j k w)])
  refine le_trans (measureReal_mono ?_) ht
  intro ω hω
  rintro (h | h)
  · field_simp at h
    linarith
  · simp only [Matrix.mul_one, one_pow, one_mul] at h
    exact (not_lt_of_ge h) hω
