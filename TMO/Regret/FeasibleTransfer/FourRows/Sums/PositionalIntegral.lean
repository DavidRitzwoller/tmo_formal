/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Sums.PositionalSum
public import ELU.Algebra.FiniteSums.QuadIntegral

/-!
# Subtracting positional terms before integration
-/

@[expose] public section
open MeasureTheory Finset Filter
open ELU
namespace TMO

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}
  {f g : I → I → I → I → Ω → ℝ}

theorem integrable_quadAverage (hi : ∀ i j k l, Integrable (f i j k l) μ) :
    Integrable (fun x ↦ quadAverage (fun i j k l ↦ f i j k l x)) μ :=
  (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hi i j k l).div_const _

theorem quadPart_integral (p : I → I → I → I → Prop) (hi : ∀ i j k l, Integrable (f i j k l) μ) :
    quadPart p (fun i j k l ↦ ∫ x, f i j k l x ∂μ) =
      ∫ x, quadPart p (fun i j k l ↦ f i j k l x) ∂μ := by
  classical
  let F := fun i j k l x ↦ if p i j k l then f i j k l x else 0
  have hF (i j k l : I) : Integrable (F i j k l) μ := by
    by_cases h : p i j k l
    · simpa [F, h] using hi i j k l
    · simp [F, h]
  refine Eq.trans ?_ (quadAverage_integral hF)
  unfold quadPart
  congr 1
  funext i j k l
  by_cases h : p i j k l <;> simp [h]

/-- The positional functions need no measurability hypotheses. Their
unrestricted sum is zero separately at each sample point. -/
theorem quadPart_positional (p : I → I → I → I → Prop)
    (hi : ∀ i j k l, Integrable (f i j k l) μ) (hg : ∀ i j k l, Integrable (g i j k l) μ)
    (v : Ω → I → ℝ) (u : Ω → Fin 2 × Fin 2 → I → I → ℝ)
    (hv : ∀ᵐ x ∂μ, ∑ i, v x i = 0)
    (hon : ∀ᵐ x ∂μ, ∀ i j k l, p i j k l →
      |f i j k l x - v x i * v x j * (v x k * v x l) * positionalSum (u x) i j k l| ≤ g i j k l x)
    (hoff : ∀ᵐ x ∂μ, ∀ i j k l, ¬ p i j k l →
      |v x i * v x j * (v x k * v x l) * positionalSum (u x) i j k l| ≤ g i j k l x) :
    |quadPart p (fun i j k l ↦ ∫ x, f i j k l x ∂μ)| ≤
      quadAverage (fun i j k l ↦ ∫ x, g i j k l x ∂μ) := by
  classical
  rw [quadPart_integral p hi, quadAverage_integral hg]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ ↦ abs_nonneg _) (integrable_quadAverage hg) ?_)
  filter_upwards [hv, hon, hoff] with x hx h1 h2
  change |quadPart p _| ≤ _
  rw [← sub_zero (quadPart p _), ← quadAverage_positional hx (u x)]
  unfold quadPart
  rw [← quadAverage_sub]
  apply abs_quadAverage_le
  intro i j k l
  by_cases h : p i j k l
  · rw [ite_eq_left h]
    exact h1 i j k l h
  · rw [ite_eq_right h, zero_sub, abs_neg]
    exact h2 i j k l h

end TMO
