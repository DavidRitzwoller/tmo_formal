import TMO.Regret.FeasibleTransfer.FourRows.Clipping.GramFourRate
import Mathlib.Tactic.Ring

open TMO
open ELU Matrix MeasureTheory Filter

-- A deterministic common load and uniformly bounded first absolute
-- moments of the four-row products suffice for the cubic rate.
example {I Ω : Type*} [Fintype I] [Nonempty I] [DecidableEq I] [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {c r : ℝ} (w : Fin d → ℝ) (δ : ℝ) (A : Matrix I I ℝ)
    (P : Ω → Matrix I I ℝ) (v : Ω → I → ℝ) (hc : 0 < c) (hd : 1 ≤ d)
    (ha : A.IsHermitian) (hr : ∀ i, (∑ k, |A i k|) ≤ Fintype.card I * r)
    (hb : (Fintype.card I : ℝ)⁻¹ ≤ r)
    (hv : ∀ᵐ x ∂μ, ∑ i, v x i = 0)
    (hg : ∀ᵐ x ∂μ, GramLocal A (P x) (fun _ ↦ r) c)
    (hi : ∀ i j k l, Integrable (rowFourth v i j k l) μ)
    (hm : ∀ i j k l, (∫ x, |rowFourth v i j k l x| ∂μ) ≤ 1)
    (hf : ∀ i j k l, Integrable
      (fun x ↦ rowFourth v i j k l x * gramDifference w δ A (P x) ![i, j, k, l]) μ) :
    |quadPart fourDistinct (fun i j k l ↦ ∫ x,
        rowFourth v i j k l x * gramDifference w δ A (P x) ![i,j,k,l] ∂μ)| ≤
      67 * gramFourFactor c * d * r ^ 3 := by
  have hr' : 0 ≤ r := le_trans (by positivity) hb
  refine (gram_four_rate (B := 1) (V := r) (U := fun _ ↦ 1) w δ A P (fun _ _ ↦ r)
    v (fun _ _ _ _ _ ↦ r) hc hd ha (by simpa using hr) (by simpa using hb)
    hr' (fun _ ↦ zero_le_one) hv hg
    (.of_forall fun _ _ _ _ _ ↦ ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩) hf
    (fun i j k l m _ ↦ (hi i j k l).abs.mul_const (r ^ m)) ?_).trans_eq ?_
  · intro i j k l m _
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hm i j k l) (pow_nonneg hr' _)
  · unfold quadMomentFactor
    ring
