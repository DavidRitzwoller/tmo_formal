/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Covariance.ResidualGramTail
public import ELU.Algebra.Matrices.RowGram
public import ELU.Statistics.Selection.ThresholdCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Threshold perturbations from removing a block of columns
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real
open ELU
namespace TMO

variable {Ω I J K : Type*} [MeasurableSpace Ω] [Finite I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {μ : Measure Ω} {X : Ω → J → I → ℝ}
  {A : Matrix I I ℝ} {B : Matrix J J ℝ} {c C L δ W E : ℝ}

/-- Selection after removing a block, with cutoff rescaled by the number
of remaining columns. -/
def residualSelection (X : Ω → J → I → ℝ) (B : Matrix J J ℝ) (e : K ↪ J)
    (δ : ℝ) (i k : I) : Set Ω :=
  {ω | ((Fintype.card J : ℝ) - Fintype.card K) * δ ≤ |rowGram (blockResidual B e (X ω)) i k|}

theorem GaussianArray.screen_perturbation (h : GaussianArray μ X A B)
    (e : K ↪ J) (i k : I) (hi : A i i = 1) (hk : A k k = 1)
    (hb : B.PosDef) (hdiag : ∀ j, B j j = 1) (hc : 0 < c) (hC : 0 ≤ C)
    (hl : ∀ x : J → ℝ, c * (∑ j, x j ^ 2) ≤ ∑ j, ∑ l, x j * B j l * x l)
    (hu : ∀ x : J → ℝ, (∑ j, ∑ l, x j * B j l * x l) ≤ C * ∑ j, x j ^ 2)
    (hL : 1 ≤ L) (hδ : |δ| ≤ 1)
    (hw : gramChangeConstant (Fintype.card K) c C + Fintype.card K ≤ W)
    (he : 8 * (Fintype.card K : ℝ) ≤ E) :
    μ.real {ω | W * L <
      |rowGram (blockResidual B e (X ω)) i k - rowGram (X ω) i k| +
      |((Fintype.card J : ℝ) - Fintype.card K) * δ - Fintype.card J * δ|} ≤
      E * exp (-L) := by
  have := h.joint.isProbabilityMeasure
  have hp := h.residual_gram_tail e i k hi hk hb hdiag hc hC hl hu (zero_le_one.trans hL)
  refine (measureReal_mono ?_).trans (hp.trans (mul_le_mul_of_nonneg_right he (exp_pos _).le))
  intro ω ho
  have hd : |((Fintype.card J : ℝ) - Fintype.card K) * δ - Fintype.card J * δ| ≤
      Fintype.card K * L := by
    rw [sub_mul, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hδ.trans hL) (by positivity)
  have hm := mul_le_mul_of_nonneg_right hw (zero_le_one.trans hL)
  rw [add_mul] at hm
  exact lt_of_add_lt_add_right ((hm.trans_lt ho).trans_le (add_le_add le_rfl hd))

end TMO
