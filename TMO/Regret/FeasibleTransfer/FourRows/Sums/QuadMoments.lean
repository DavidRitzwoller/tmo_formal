/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Sums.QuadRate
public import TMO.Regret.FeasibleTransfer.FourRows.Sums.PositionalIntegral
import Mathlib.Tactic.Ring

/-!
# Three weighted moments for a four-row sum
-/

@[expose] public section
open MeasureTheory
open ELU
namespace TMO

variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω] {μ : Measure Ω}
  {w : I → I → ℝ} {C V : ℝ} {U : ℕ → ℝ}

theorem weighted_quadRemainder (hw : ∀ i k, 0 ≤ w i k) (hc : 0 ≤ C)
    (i j k l : I) (W r : Ω → ℝ)
    (hi : ∀ m ∈ Set.Icc 1 3, Integrable (fun x ↦ |W x| * r x ^ (m : ℕ)) μ)
    (hm : ∀ m ∈ Set.Icc 1 3, (∫ x, |W x| * r x ^ m ∂μ) ≤ U m * V ^ m) :
    Integrable (fun x ↦ |W x| * (C * quadRemainder w i j k l (r x))) μ ∧
    (∫ x, |W x| * (C * quadRemainder w i j k l (r x)) ∂μ) ≤
      C * (U 1 * V * quadLinear w i j k l + U 2 * V ^ 2 * quadQuadratic w i j k l +
        U 3 * V ^ 3) := by
  let q := quadLinear w i j k l
  let t := quadQuadratic w i j k l
  have h1 := (hi 1 ⟨by decide, by decide⟩).const_mul q
  have h2 := (hi 2 ⟨by decide, by decide⟩).const_mul t
  have h3 := hi 3 ⟨by decide, by decide⟩
  have he : (fun x ↦ |W x| * (C * quadRemainder w i j k l (r x))) =
      fun x ↦ C * (q * (|W x| * r x ^ 1) + t * (|W x| * r x ^ 2) + |W x| * r x ^ 3) := by
    funext x
    unfold quadRemainder q t
    ring
  rw [he]
  refine ⟨((h1.add h2).add h3).const_mul C, ?_⟩
  have h12 : Integrable (fun x ↦ q * (|W x| * r x ^ 1) + t * (|W x| * r x ^ 2)) μ :=
    h1.add h2
  rw [integral_const_mul, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul]
  have hq := mul_le_mul_of_nonneg_left (hm 1 ⟨by decide, by decide⟩) (quadLinear_nonneg hw i j k l)
  have ht := mul_le_mul_of_nonneg_left (hm 2 ⟨by decide, by decide⟩)
    (quadQuadratic_nonneg hw i j k l)
  refine mul_le_mul_of_nonneg_left ((add_le_add (add_le_add hq ht)
    (hm 3 ⟨by decide, by decide⟩)).trans_eq ?_) hc
  ring

end TMO
