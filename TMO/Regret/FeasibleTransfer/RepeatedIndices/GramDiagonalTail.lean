/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Tails.ProjectedGramTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Missing a diagonal entry of a Gaussian Gram matrix
-/

@[expose] public section
open MeasureTheory Matrix Finset Real
open scoped symmDiff
open ELU
namespace TMO

variable {Ω I J : Type*} [MeasurableSpace Ω]
  [Fintype J] [DecidableEq J] {μ : Measure Ω} {A P : Matrix I I ℝ}
  {B : Matrix J J ℝ} {C δ : ℝ} {i : I} {X : Ω → J → I → ℝ}

/-- A miss at a raw threshold no larger than half the expected
diagonal. Only the variance of the selected row has to be positive. -/
theorem GaussianArray.gram_diagonal_miss [Finite I] (h : GaussianArray μ X A B)
    (hb : B.IsHermitian) (hc : 0 < C) (hu : ∀ j, hb.eigenvalues j ≤ C)
    (hi : 0 < A i i) (hd : δ ≤ A i i * ((∑ j, B j j) / 2)) :
    μ.real {ω | |rowGram (X ω) i i| < δ} ≤ exp (-((∑ j, B j j) / (16 * C))) := by
  have := h.joint.isProbabilityMeasure
  classical
  let := Fintype.ofFinite I
  let D : Matrix I I ℝ := diagonal fun _ ↦ (√(A i i))⁻¹
  have hv : (D * A * Dᵀ) i i = 1 := by
    rw [show D = diagonal (fun _ ↦ (√(A i i))⁻¹) from rfl,
      diagonal_transpose, mul_diagonal, diagonal_mul, mul_right_comm, ← sq, inv_pow,
      Real.sq_sqrt hi.le, inv_mul_cancel₀ hi.ne']
  refine le_trans (measureReal_mono ?_) ((h.rows D).transpose.norm_lower_tail hb i hv hc hu)
  intro ω hω
  change |rowGram (X ω) i i| < δ at hω
  change (∑ j, mixRows D (X ω) j i ^ 2) ≤ _
  have hD (j : J) : mixRows D (X ω) j i = (√(A i i))⁻¹ * X ω j i := by
    simp [mixRows, D, diagonal_apply]
  simp_rw [hD, mul_pow, inv_pow, Real.sq_sqrt hi.le, ← Finset.mul_sum]
  rw [inv_mul_le_iff₀ hi]
  simpa only [sq, rowGram] using ((le_abs_self _).trans (hω.le.trans hd))

theorem GaussianArray.gram_diagonal_change [Fintype I] (h : GaussianArray μ X A B)
    (hb : B.IsHermitian) (hc : 0 < C) (hu : ∀ j, hb.eigenvalues j ≤ C)
    (hi : 1 / 2 ≤ A i i) (hp : 1 / 2 ≤ (P * A * Pᵀ) i i)
    (ht : 0 ≤ ∑ j, B j j) (hd : δ ≤ (∑ j, B j j) / 4) :
    μ.real ({ω | δ ≤ |rowGram (mixRows P (X ω)) i i|} ∆ {ω | δ ≤ |rowGram (X ω) i i|}) ≤
      2 * exp (-((∑ j, B j j) / (16 * C))) := by
  have := h.joint.isProbabilityMeasure
  have hl (a : ℝ) (ha : 1 / 2 ≤ a) : δ ≤ a * ((∑ j, B j j) / 2) := by
    nlinarith
  have h₁ := TMO.GaussianArray.gram_diagonal_miss h hb hc hu (i := i) (by linarith) (hl _ hi)
  have h₂ := TMO.GaussianArray.gram_diagonal_miss (h.rows P) hb hc hu
    (i := i) (by linarith) (hl _ hp)
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  intro ω hω
  rcases hω with hω | hω
  · left
    change |rowGram (X ω) i i| < δ
    exact lt_of_not_ge hω.2
  · right
    change |rowGram (mixRows P (X ω)) i i| < δ
    exact lt_of_not_ge hω.2

end TMO
