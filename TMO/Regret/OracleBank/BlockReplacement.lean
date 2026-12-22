/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.QuadraticChange
public import ELU.Statistics.Selection.RandomQuadraticBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer a common quadratic block to individual coefficient matrices

The reference coefficient may depend on the same data. Its distance
from the independent block coefficient is measured by the sum of the
squared trace difference and the variance of the difference form.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
open ELU
namespace TMO
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {m : ℕ}
  {μ : Measure Ω} {A B : Ω → Matrix I I ℝ} {X : Ω → Fin m → I → ℝ}
  {M : Matrix I I ℝ} {G : Matrix (Fin m) (Fin m) ℝ} {C R : ℝ}

/-- A single block comparison. Only B has to be independent of X. -/
theorem MatrixChoice.block_replacement (ha : MatrixChoice A) (hb : MatrixChoice B)
    (h : GaussianArray μ X M G) (hi : IndepFun X B μ) (hm : M.PosSemidef)
    (hg : G.PosSemidef) (hd : ∀ j, G j j = 1) (hn : 0 < m)
    (hs : (∑ i, ∑ j, G i j ^ 2) ≤ (m : ℝ) * C)
    {Z : Ω → Fin m → ℝ} (hz : ∀ i, MemLp (fun ω ↦ Z ω i) 2 μ)
    (he : ∀ i, (∫ ω, (Z ω i - quadraticValue (B ω) (X ω i)) ^ 2 ∂μ) ≤ R)
    (ht : (∫ ω, quadraticCost (A ω - B ω) M ∂μ) ≤ R) :
    (∫ ω, blockLoss (Z ω) (A ω * M).trace (quadraticVariance (A ω) M) ∂μ) ≤
      8 * R + 72 * (C / m) * ∫ ω, quadraticVariance (B ω) M ∂μ := by
  have := h.joint.isProbabilityMeasure
  let Q := fun ω i ↦ quadraticValue (B ω) (X ω i)
  let E := fun ω i ↦ (Z ω i - Q ω i) ^ 2
  let W := fun ω ↦ quadraticCost (A ω - B ω) M
  let F := fun ω ↦ (sampleMean (Q ω) - (B ω * M).trace) ^ 2
  let H := fun ω ↦ max 0 (quadraticVariance (B ω) M / 2 - sampleSpread (Q ω))
  have hq (i) : MemLp (fun ω ↦ Q ω i) 2 μ :=
    hb.quadratic_moments (h.column i (hd i)) 2 (by simp)
  have hE (i) : Integrable (fun ω ↦ E ω i) μ := ((hz i).sub (hq i)).integrable_sq
  have hW : Integrable W μ :=
    ((ha.sub hb).moments (fun a ↦ quadraticCost a M)).integrable
  have hF : Integrable F μ :=
    ((memLp_sampleMean (X := fun i ω ↦ Q ω i) hq).sub
      (hb.moments (fun a ↦ (a * M).trace) 2 (by simp))).integrable_sq
  have hH : Integrable H μ := (integrable_const (0 : ℝ)).sup
    ((hb.moments (fun a ↦ quadraticVariance a M / 2)).integrable.sub
      (sampleSpread_integrable hq))
  have hL := integrable_blockLoss (X := Z) hz
    (ha.moments (fun a ↦ (a * M).trace) 2 (by simp))
    (ha.moments (fun a ↦ quadraticVariance a M)).integrable
  have hp : (∫ ω, sampleMean (E ω) ∂μ) ≤ R := by
    rw [integral_sampleMean hE]
    exact (sampleMean_mono he).trans_eq (sampleMean_const hn R)
  have hi' := integrable_sampleMean hE
  have hf := ((hi'.add hW).add hF).add hH
  have hb' := hb.quadratic_block h hi hm hg hd hs hn
  refine (integral_mono hL (hf.const_mul 4) ?_).trans ?_
  · intro ω
    have hs' := (ha.symmetric ω).sub (hb.symmetric ω)
    have hu := blockLoss_compare hn (Z ω) (Q ω) (A ω * M).trace (B ω * M).trace
      (quadraticVariance_nonneg hm hs') (quadraticVariance_change hm
        (ha.symmetric ω) (hb.symmetric ω))
    simp only [Pi.add_apply, W, quadraticCost, Matrix.sub_mul, trace_sub, E, F, H]
    simp only [quadraticVariance, Matrix.sub_mul, Matrix.mul_sub, trace_sub] at hu ⊢
    exact hu.trans_eq (by ring)
  · rw [integral_const_mul, integral_add' ((hi'.add hW).add hF) hH,
      integral_add' (hi'.add hW) hF, integral_add' hi' hW]
    have h₁ : (∫ ω, F ω ∂μ) ≤ C / m * ∫ ω, quadraticVariance (B ω) M ∂μ := hb'.1
    have h₂ : (∫ ω, H ω ∂μ) ≤ 17 * C / m * ∫ ω, quadraticVariance (B ω) M ∂μ := hb'.2
    change (∫ ω, W ω ∂μ) ≤ R at ht
    rw [mul_div_assoc] at h₂
    linarith only [hp, ht, h₁, h₂]

end TMO
