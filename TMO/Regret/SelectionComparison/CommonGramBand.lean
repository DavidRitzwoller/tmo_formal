/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Tails.GramBand
public import TMO.Regret.SelectionComparison.ScreenPerturbation

/-!
# A common band for diagonal and off-diagonal Gram entries
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real Finset
open ELU
namespace TMO

variable {Ω I J : Type*} [MeasurableSpace Ω] [Finite I] [Fintype J] [DecidableEq J]
  {μ : Measure Ω} {X : Ω → J → I → ℝ} {A : Matrix I I ℝ}
  {B : Matrix J J ℝ} {c C w q α δ : ℝ}

/-- On the diagonal the boundary event implies a lower tail for the
squared norm, unless the uniform width bound is already trivial. -/
theorem GaussianArray.common_gram_band (h : GaussianArray μ X A B) (i k : I)
    (hi : A i i = 1) (hk : A k k = 1) (hs : A k i = A i k)
    (hb : B.IsHermitian) (hc : 0 < c) (hC : 0 < C)
    (hr : i ≠ k → c ≤ 1 - A i k ^ 2)
    (hl : ∀ x : J → ℝ, c * (∑ j, x j ^ 2) ≤ ∑ j, ∑ l, x j * B j l * x l)
    (hu : ∀ j, hb.eigenvalues j ≤ C) (ht : 0 < ∑ j, B j j)
    (hδ : δ ≤ (∑ j, B j j) / 4) (hw : 0 < w) (ha : 0 < α) (hq : 0 ≤ q)
    (hd : 3 * w ≤ q * √(c ^ 2 * ((∑ j, B j j) / 2)))
    (hsq : 4 * w ≤ q * (∑ j, B j j)) :
    μ.real {ω | |(|rowGram (X ω) i k| - δ)| ≤ w} ≤
      2 * min q (α * μ.real {ω | δ ≤ |rowGram (X ω) i k|} +
        (1 + α⁻¹) * q ^ 2) + exp (-((∑ j, B j j) / (16 * C))) := by
  have := h.joint.isProbabilityMeasure
  by_cases hik : i = k
  · subst k
    by_cases ht' : q ≤ 1
    · refine le_trans (measureReal_mono ?_) ((h.transpose.norm_lower_tail hb i hi hC hu).trans
        (le_add_of_nonneg_left (mul_nonneg (by norm_num)
          (le_min hq (add_nonneg (mul_nonneg ha.le measureReal_nonneg) (by positivity))))))
      intro ω ho
      have hg := hsq.trans (mul_le_of_le_one_left ht.le ht')
      have hv := (abs_le.mp (show |(|rowGram (X ω) i i| - δ)| ≤ w from ho)).2
      have hp := le_abs_self (rowGram (X ω) i i)
      change (∑ j, X ω j i ^ 2) ≤ _
      simp only [rowGram, sq] at hp hv ⊢
      linarith only [hg,hv,hp,hδ]
    have h1 := le_of_not_ge ht'
    have h2 : 1 ≤ (1 + α⁻¹) * q ^ 2 :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (one_le_pow₀ h1)
    exact measureReal_le_one.trans ((one_le_mul_of_one_le_of_one_le (by norm_num)
      (le_min h1 (le_add_of_nonneg_of_le (mul_nonneg ha.le measureReal_nonneg) h2))).trans
      (le_add_of_nonneg_right (exp_pos _).le))
  exact h.gram_band i k hi hk hs hb hc hC (hr hik) hl hu ht δ hw ha hq hd

end TMO
