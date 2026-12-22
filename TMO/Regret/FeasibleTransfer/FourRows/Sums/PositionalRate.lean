/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Sums.QuadMoments

/-!
# An averaged bound after subtracting positional terms
-/

@[expose] public section
open MeasureTheory Filter
open ELU
namespace TMO

variable {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The four row weights, with the original pair order. -/
noncomputable def rowFourth (v : Ω → I → ℝ) (i j k l : I) (x : Ω) :=
  v x i * v x j * (v x k * v x l)

variable [Fintype I] [Nonempty I] [DecidableEq I]
  {w : I → I → ℝ} {C V B : ℝ} {U : ℕ → ℝ}

theorem quadPart_positional_rate
    (hw : ∀ i k, 0 ≤ w i k) (hs : ∀ i k, w i k = w k i)
    (hr : ∀ i, (∑ k, w i k) ≤ Fintype.card I * (B * V))
    (hb : (Fintype.card I : ℝ)⁻¹ ≤ B * V)
    (hV : 0 ≤ V) (hc : 0 ≤ C) (hu : ∀ m, 0 ≤ U m)
    (v : Ω → I → ℝ) (F r : I → I → I → I → Ω → ℝ) (u : Ω → Fin 2 × Fin 2 → I → I → ℝ)
    (hv : ∀ᵐ x ∂μ, ∑ i, v x i = 0)
    (hf : ∀ i j k l, Integrable (fun x ↦ rowFourth v i j k l x * F i j k l x) μ)
    (hi : ∀ i j k l, ∀ m ∈ Set.Icc 1 3,
      Integrable (fun x ↦ |rowFourth v i j k l x| * r i j k l x ^ (m : ℕ)) μ)
    (hm : ∀ i j k l, ∀ m ∈ Set.Icc 1 3,
      (∫ x, |rowFourth v i j k l x| * r i j k l x ^ m ∂μ) ≤ U m * V ^ m)
    (hon : ∀ᵐ x ∂μ, ∀ i j k l, fourDistinct i j k l →
      |F i j k l x - positionalSum (u x) i j k l| ≤ C * quadRemainder w i j k l (r i j k l x))
    (hoff : ∀ᵐ x ∂μ, ∀ i j k l, ¬ fourDistinct i j k l →
      |positionalSum (u x) i j k l| ≤ C * quadRemainder w i j k l (r i j k l x)) :
    |quadPart fourDistinct (fun i j k l ↦ ∫ x, rowFourth v i j k l x * F i j k l x ∂μ)| ≤
      C * quadMomentFactor B U * V ^ 3 := by
  have H (i j k l : I) := weighted_quadRemainder hw hc i j k l (rowFourth v i j k l)
    (r i j k l) (hi i j k l) (hm i j k l)
  refine (quadPart_positional fourDistinct hf (fun i j k l ↦ (H i j k l).1) v u hv ?_ ?_).trans
    (quadAverage_moment_rate hw hs hr hb hV hc hu fun i j k l ↦ (H i j k l).2)
  · filter_upwards [hon] with x hx
    intro i j k l hd
    unfold rowFourth
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hx i j k l hd) (abs_nonneg _)
  · filter_upwards [hoff] with x hx
    intro i j k l hd
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx i j k l hd) (abs_nonneg _)

end TMO
