/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.SelectionTails
public import ELU.Algebra.Matrices.CenteredFrobenius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A lower bound for the variance of a centered selected quadratic form
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset
open ELU
namespace TMO

variable {Ω : Type*} [MeasurableSpace Ω] {n s : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Fin n → Fin n → Set Ω}
  {A : Ω → Matrix (Fin n) (Fin n) ℝ} {M : Matrix (Fin n) (Fin n) ℝ} {p ε c r K : ℝ}

theorem SelectionMatrix.centered_energy (ha : SelectionMatrix A U)
    (hn : 0 < n) (hm : M.PosDef) (hc : 0 < c)
    (hl : ∀ x : Fin n → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * M i j * x j)
    (ω : Ω) (ht : (n : ℝ) ^ 2 * p / 2 ≤ selectionCount (A ω))
    (hr : rowSquareSum (A ω) ≤ (n : ℝ) ^ 3 * p / 8) :
    c ^ 2 * (n : ℝ) ^ 2 * p ≤
      2 * quadraticVariance (A ω) (centeringMatrix n * M * (centeringMatrix n)ᵀ) := by
  have he := centered_quadraticVariance_lower hn (ha.choice.symmetric ω) hm hc hl
  simp_rw [ha.entry_sq] at he
  have hu : 2 * rowSquareSum (A ω) / n ≤ (n : ℝ) ^ 2 * p / 4 :=
    (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr (by linarith)
  unfold rowSquareSum at hu
  unfold selectionCount at ht
  linarith only [he, mul_le_mul_of_nonneg_left (sub_le_sub ht hu) (sq_nonneg c)]

/-- Unless the baseline inclusion probability is of order the error budget,
the projected variance retains a fixed fraction of the expected count.
The second alternative has a constant independent of the confidence level. -/
theorem SelectionMatrix.energy_tail (ha : SelectionMatrix A U)
    (hn : 0 < n) (hm : M.PosDef) (hc : 0 < c)
    (hl : ∀ x : Fin n → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * M i j * x j)
    (a : Fin n → Fin n → ℝ) (hs : ∀ i, #{k | k ≠ i ∧ a i k ≠ 0} ≤ s)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ i j, a i j = 0 → μ.real (U i j) = p)
    (hd : ∀ i j k l, a i k = 0 → a i l = 0 → a j k = 0 → a j l = 0 →
      eventCov μ (U i j) (U k l) = 0)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hk : 0 ≤ K) (hr : 0 ≤ r)
    (hsr : (s : ℝ) + 1 ≤ 2 * n * r)
    (hj : ∀ i j k, a i j = 0 → a i k = 0 → a j k = 0 →
      μ.real (U i j ∩ U i k) ≤ ε * p / 64 + K * r) :
    μ.real {ω | ¬(p ≤ (512 + 64 * K) / ε * r ∨
      c ^ 2 * (n : ℝ) ^ 2 * p ≤
        2 * quadraticVariance (A ω) (centeringMatrix n * M * (centeringMatrix n)ᵀ))} ≤ ε := by
  by_cases h : p ≤ (512 + 64 * K) / ε * r
  · simpa [h] using hε.1.le
  have he := hε.1
  have hpos := lt_of_not_ge h
  have hp' : 0 < p := lt_of_le_of_lt (by positivity) hpos
  rw [div_mul_eq_mul_div, div_lt_iff₀ he] at hpos
  have ht : (s : ℝ) + 1 ≤ n * (ε * p / 256) := by
    have h0 : 2 * r ≤ ε * p / 256 := by linarith [mul_nonneg hk hr]
    exact hsr.trans (by linarith [mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) n)])
  have hu := ha.count_tail a hs ⟨hp',hp.2⟩ hz hd hn hε ht
  have hv := ha.rows_tail (μ := μ) a hs hn hp' he ht (fun i j k hij hik hjk ↦
    (hj i j k hij hik hjk).trans (by linarith))
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hu hv).trans_eq (add_halves _)))
  intro ω hω
  by_contra hn'
  exact hω (Or.inr (TMO.SelectionMatrix.centered_energy ha hn hm hc hl ω
    (le_of_not_gt (fun h ↦ hn' (Or.inl h))) (le_of_not_gt (fun h ↦ hn' (Or.inr h)))))

end TMO
