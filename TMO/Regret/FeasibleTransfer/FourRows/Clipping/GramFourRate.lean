/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Clipping.GramFourBound

/-!
# Distinct-row part of the weighted Gram covariance change
-/

@[expose] public section
open Matrix MeasureTheory Filter
open ELU
namespace TMO

variable {I Ω : Type*} [Fintype I] [Nonempty I] [DecidableEq I] [MeasurableSpace Ω]
  {μ : Measure Ω} {d : ℕ} {c B V : ℝ} {U : ℕ → ℝ}

/-- The transformations and the local row bounds may depend on the sample.
Only the weighted mixed changes and the three absolute moments must be integrable. -/
theorem gram_four_rate (w : Fin d → ℝ) (δ : ℝ) (A : Matrix I I ℝ)
    (P : Ω → Matrix I I ℝ) (L v : Ω → I → ℝ) (r : I → I → I → I → Ω → ℝ)
    (hc : 0 < c) (hd : 1 ≤ d) (ha : A.IsHermitian)
    (hr : ∀ i, (∑ k, |A i k|) ≤ Fintype.card I * (B * V))
    (hb : (Fintype.card I : ℝ)⁻¹ ≤ B * V)
    (hV : 0 ≤ V) (hu : ∀ m, 0 ≤ U m)
    (hv : ∀ᵐ x ∂μ, ∑ i, v x i = 0)
    (hg : ∀ᵐ x ∂μ, GramLocal A (P x) (L x) c)
    (hl : ∀ᵐ x ∂μ, ∀ i j k l, FourLoads (L x) i j k l (r i j k l x))
    (hf : ∀ i j k l, Integrable
      (fun x ↦ rowFourth v i j k l x * gramDifference w δ A (P x) ![i, j, k, l]) μ)
    (hi : ∀ i j k l, ∀ m ∈ Set.Icc 1 3,
      Integrable (fun x ↦ |rowFourth v i j k l x| * r i j k l x ^ (m : ℕ)) μ)
    (hm : ∀ i j k l, ∀ m ∈ Set.Icc 1 3,
      (∫ x, |rowFourth v i j k l x| * r i j k l x ^ m ∂μ) ≤ U m * V ^ m) :
    |quadPart fourDistinct (fun i j k l ↦ ∫ x,
        rowFourth v i j k l x * gramDifference w δ A (P x) ![i, j, k, l] ∂μ)| ≤
      gramFourFactor c * d * quadMomentFactor B U * V ^ 3 := by
  have hs (i k : I) : |A i k| = |A k i| := congrArg abs (show A i k = A k i from ha.apply k i)
  refine quadPart_positional_rate (fun i k ↦ abs_nonneg (A i k)) hs hr hb hV
    (mul_nonneg (gramFourFactor_nonneg hc) (Nat.cast_nonneg d)) hu v
    (fun i j k l x ↦ gramDifference w δ A (P x) ![i, j, k, l]) r
    (fun x ↦ clippedGramEntry w δ A (P x) (L x) c) hv hf hi hm ?_ ?_
  · filter_upwards [hg, hl] with x hx hx'
    exact fun i j k l h ↦ hx.distinct_bound (hx' i j k l) h hd w δ
  · filter_upwards [hg, hl] with x hx hx'
    exact fun i j k l h ↦ hx.repeated_bound (hx' i j k l) h hd w δ

end TMO
