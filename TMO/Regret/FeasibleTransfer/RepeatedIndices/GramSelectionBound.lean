/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.RepeatedIndices.GramDiagonalTail
public import TMO.Regret.FeasibleTransfer.RepeatedIndices.GramWidthBound
public import ELU.Statistics.Regression.RemovedCovariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Threshold crossings at a pair of rows
-/

@[expose] public section
open MeasureTheory Matrix Finset Real
open scoped symmDiff
open ELU
namespace TMO

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
  {μ : Measure Ω} {A P : Matrix I I ℝ} {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
  {c C L v r : ℝ} {i k : I} {X : Ω → Fin d → I → ℝ}

/-- An affine bound in the local covariance change, valid also when
the transformed rows are far from the original ones. -/
theorem GaussianArray.gram_selection_linear (h : GaussianArray μ X A B)
    (ha : A.PosSemidef) (hb : B.PosDef) (hc : 0 < c) (hC : 0 < C)
    (hu : ∀ j, hb.1.eigenvalues j ≤ C)
    (hlo : ∀ x : Fin d → ℝ, c * (∑ j, x j ^ 2) ≤ ∑ j, ∑ l, x j * B j l * x l)
    (hd : 0 < d) (hl : 1 ≤ L) (hi : A i i = 1) (hk : A k k = 1)
    (hn : c ≤ 1 - A i k ^ 2) (hv : 0 < v) (hr : v ≤ r)
    (h₁ : RemovalBound A P i i r) (h₂ : RemovalBound A P i k r)
    (h₃ : RemovalBound A P k k r) (ht : d * c ≤ ∑ j, B j j)
    (he : exp (-((∑ j, B j j) / (16 * C))) ≤ v) (hv' : exp (-L) ≤ v) (δ : ℝ) :
    μ.real ({ω | δ ≤ |rowGram (mixRows P (X ω)) i k|} ∆ {ω | δ ≤ |rowGram (X ω) i k|}) ≤
      (2 * gramMultiplier d c C v L + 5) * r := by
  have := h.joint.isProbabilityMeasure
  have hL := zero_lt_one.trans_le hl
  have hp := hv.trans_le hr
  have hg : 0 ≤ gramMultiplier d c C v L * r := by unfold gramMultiplier; positivity
  by_cases hs : r ≤ 1
  · have hw := gramWidth_pos hd hC hp hL
    have hh := h.gram_change_selection ha hb hc hC hu hlo hd hL hi hk hn
      (h₂.gramChange h₁ h₃ hi hs) (lt_of_lt_of_le (by positivity) ht) δ hw le_rfl hg
      (gramWidth_scaled hd hc hC hl hv hr ht)
    exact hh.trans (by linarith)
  · exact measureReal_le_one.trans (by linarith)

/-- A quadratic bound for diagonal crossings. -/
theorem GaussianArray.gram_selection_quadratic (h : GaussianArray μ X A B)
    (hb : B.IsHermitian) (hc : 0 < C) (hu : ∀ j, hb.eigenvalues j ≤ C)
    (hi : A i i = 1) (hp : RemovalBound A P i i r)
    (ht : 0 ≤ ∑ j, B j j) (he : exp (-((∑ j, B j j) / (16 * C))) ≤ r ^ 2)
    {δ : ℝ} (hd : δ ≤ (∑ j, B j j) / 4) :
    μ.real ({ω | δ ≤ |rowGram (mixRows P (X ω)) i i|} ∆ {ω | δ ≤ |rowGram (X ω) i i|}) ≤
      36 * r ^ 2 := by
  have := h.joint.isProbabilityMeasure
  by_cases hr : r ≤ 1 / 6
  · have hp' : 1 / 2 ≤ (P * A * Pᵀ) i i := by linarith [(abs_le.mp hp.fitted).1]
    exact (TMO.GaussianArray.gram_diagonal_change h hb hc hu (i := i) (by linarith) hp' ht hd).trans
      (by linarith [sq_nonneg r])
  · exact measureReal_le_one.trans (by nlinarith)

end TMO
