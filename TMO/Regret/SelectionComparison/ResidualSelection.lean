/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.SelectionComparison.CommonGramBand

/-!
# Two screening matrices formed by removing different regressor blocks
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real Finset
open scoped symmDiff
open ELU
namespace TMO

variable {Ω I J K D : Type*} [MeasurableSpace Ω] [Finite I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D]
  {μ : Measure Ω} {X : Ω → J → I → ℝ} {A : Matrix I I ℝ}
  {B : Matrix J J ℝ} {c C L W E q α δ : ℝ}

/-- The first bound controls absolute errors uniformly in the row correlation.
The second is useful for rare events. Both include diagonal entries. -/
theorem GaussianArray.residual_selection_comparison (h : GaussianArray μ X A B)
    (e : K ↪ J) (f : D ↪ J) (i k : I)
    (hi : A i i = 1) (hk : A k k = 1) (hs : A k i = A i k)
    (hb : B.PosDef) (hdiag : ∀ j, B j j = 1) (hc : 0 < c) (hC : 0 < C)
    (hr : i ≠ k → c ≤ 1 - A i k ^ 2)
    (hl : ∀ x : J → ℝ, c * (∑ j, x j ^ 2) ≤ ∑ j, ∑ l, x j * B j l * x l)
    (hu : ∀ x : J → ℝ, (∑ j, ∑ l, x j * B j l * x l) ≤ C * ∑ j, x j ^ 2)
    (hspec : ∀ j, hb.1.eigenvalues j ≤ C) (ht : 0 < (Fintype.card J : ℝ))
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1/4)) (hL : 1 ≤ L)
    (ha : 0 < α) (ha' : α ≤ 1/4) (hq : 0 ≤ q)
    (hW : 0 < W) (hw1 : gramChangeConstant (Fintype.card K) c C + Fintype.card K ≤ W)
    (hw2 : gramChangeConstant (Fintype.card D) c C + Fintype.card D ≤ W)
    (he1 : 8 * (Fintype.card K : ℝ) ≤ E) (he2 : 8 * (Fintype.card D : ℝ) ≤ E)
    (het : exp (-((Fintype.card J : ℝ) / (16 * C))) ≤ E * exp (-L))
    (hd : 3 * (W * L) ≤ q * √(c ^ 2 * ((Fintype.card J : ℝ) / 2)))
    (hsq : 4 * (W * L) ≤ q * Fintype.card J) :
    μ.real (residualSelection X B e δ i k ∆ residualSelection X B f δ i k) ≤
      min (4 * q + 4 * (E * exp (-L)))
        (8 * α * μ.real (residualSelection X B f δ i k) + 8 * (1 + α⁻¹) * q ^ 2 +
          8 * (E * exp (-L))) := by
  have := h.joint.isProbabilityMeasure
  have hE : 0 ≤ E := le_trans (by positivity) he1
  have hδ' : |δ| ≤ 1 := by rw [abs_of_nonneg hδ.1]; linarith [hδ.2]
  have htr : (∑ j, B j j) = (Fintype.card J : ℝ) := by simp [hdiag]
  have htt : 0 < ∑ j, B j j := htr.symm ▸ ht
  have hd' : Fintype.card J * δ ≤ (∑ j, B j j) / 4 := by
    rw [htr]
    exact (mul_le_mul_of_nonneg_left hδ.2 ht.le).trans_eq (by ring)
  have h1 := TMO.GaussianArray.screen_perturbation h e i k hi hk hb
    hdiag hc hC.le hl hu hL hδ' hw1 he1
  have h2 := TMO.GaussianArray.screen_perturbation h f i k hi hk hb
    hdiag hc hC.le hl hu hL hδ' hw2 he2
  have h3 := TMO.GaussianArray.common_gram_band h i k hi hk hs hb.1 hc hC hr hl hspec htt hd'
    (mul_pos hW (zero_lt_one.trans_le hL)) ha hq (by rwa [htr]) (by rwa [htr])
  rw [htr] at h3
  exact relative_threshold_crossing ha.le ha' (by positivity) h1 h2
    (h3.trans (add_le_add le_rfl het))

end TMO
