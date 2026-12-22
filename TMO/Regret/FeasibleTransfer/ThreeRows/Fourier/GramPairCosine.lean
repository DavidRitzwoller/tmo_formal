/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.GramPairTaylor
public import ELU.Probability.Gaussian.CharacteristicFunctions.QuadraticArrayLaw
public import ELU.Probability.Gaussian.Perturbation.Smoothing.CanonicalArray
public import ELU.Analysis.Fourier.RectangleTest
import Mathlib.Tactic.Ring

/-!
# Joint cosine transform of a pair of Gaussian Gram entries
-/

@[expose] public section
open MeasureTheory Matrix Real Finset
open ELU
namespace TMO

variable {d : ℕ} {S : Matrix (Fin 4) (Fin 4) ℝ}

/-- The square-root normalization of one entry of a weighted Gram matrix. -/
noncomputable def gramComponent {I : Type*} (w : Fin d → ℝ) (i k : I) (x : Fin d → I → ℝ) :=
  (∑ j, w j * (x j i * x j k)) / √d

theorem measurable_gramComponent {I : Type*} (w : Fin d → ℝ) (i k : I) :
    Measurable (gramComponent w i k) := by
  unfold gramComponent
  fun_prop

noncomputable def gramCosine (w : Fin d → ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ) (u v : ℝ) :=
  ((arrayPhi (gramPairSymbol w u v) S).re + (arrayPhi (gramPairSymbol w u (-v)) S).re) / 2

theorem gramPairSymbol_value (w : Fin d → ℝ) (u v : ℝ) (x : Fin d → Fin 4 → ℝ) :
    (∑ j, quadraticValue (gramPairSymbol w u v j) (x j)) =
      u * gramComponent w 0 1 x + v * gramComponent w 2 3 x := by
  simp only [gramComponent, sum_div, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [gramPairSymbol, gramPairMatrix_value]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Fin d → Fin 4 → ℝ}

theorem GaussianArray.gramPair_real (h : GaussianArray μ X S 1) (hs : S.PosSemidef)
    (hm : Measurable X) (w : Fin d → ℝ) (u v : ℝ) :
    (arrayPhi (gramPairSymbol w u v) S).re =
      ∫ ω, cos (u * gramComponent w 0 1 (X ω) + v * gramComponent w 2 3 (X ω)) ∂μ := by
  have := h.joint.isProbabilityMeasure
  let f := fun ω ↦ u * gramComponent w 0 1 (X ω) + v * gramComponent w 2 3 (X ω)
  have hf : Measurable f := by
    unfold f gramComponent
    fun_prop
  have hi : Integrable (fun ω ↦ Complex.exp (Complex.I * (f ω : ℂ))) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (.of_forall fun _ ↦ (Complex.norm_exp_I_mul_ofReal _).le)
  rw [← h.arrayPhi_eq hs]
  simp_rw [gramPairSymbol_value]
  refine (integral_re hi).symm.trans (integral_congr_ae (.of_forall fun ω ↦ ?_))
  simp [RCLike.re_to_complex, Complex.exp_re, f]

theorem GaussianArray.gramCosine_eq (h : GaussianArray μ X S 1) (hs : S.PosSemidef)
    (hm : Measurable X) (w : Fin d → ℝ) :
    gramCosine w S = cosinePair μ (gramComponent w 0 1 ∘ X) (gramComponent w 2 3 ∘ X) := by
  have := h.joint.isProbabilityMeasure
  funext u v
  have hi (t : ℝ) : Integrable
      (fun ω ↦ cos (u * gramComponent w 0 1 (X ω) + t * gramComponent w 2 3 (X ω))) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun _ ↦ ?_)
    · unfold gramComponent
      fun_prop
    rw [Real.norm_eq_abs]
    exact abs_cos_le_one _
  rw [gramCosine, TMO.GaussianArray.gramPair_real h hs hm, TMO.GaussianArray.gramPair_real h hs hm,
    ← integral_add (hi v) (hi (-v)), ← integral_div, cosinePair]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [neg_mul, ← sub_eq_add_neg, cos_add, cos_sub]
  ring

theorem gramCosine_eq (hs : S.PosSemidef) (w : Fin d → ℝ) :
    gramCosine w S = cosinePair (centeredArrayLaw (Fin d) S)
      (gramComponent w 0 1) (gramComponent w 2 3) :=
  TMO.GaussianArray.gramCosine_eq (gaussianArray_id (Fin d) hs) hs measurable_id w

theorem measurable_gramCosine (hs : S.PosSemidef) (w : Fin d → ℝ) :
    Measurable (Function.uncurry (gramCosine w S)) := by
  have := centeredArrayLaw_probability (Fin d) S
  rw [gramCosine_eq hs]
  exact measurable_cosinePair (measurable_gramComponent _ _ _) (measurable_gramComponent _ _ _)

end TMO
