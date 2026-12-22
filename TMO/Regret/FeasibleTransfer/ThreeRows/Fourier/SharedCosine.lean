/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.SharedReference
public import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.GramCosineChord
import Mathlib.Tactic.Ring

/-!
# First-order term in the mixed change of two Gram transforms
-/

@[expose] public section
open MeasureTheory Matrix Real
open ELU
namespace TMO

/-- Two nearby covariance matrices for a pair of products with a common first row. -/
structure SharedStep (r e : ℝ) (T S : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  first : InCovBall sharedReference r T
  second : InCovBall sharedReference r S
  change : ∀ i j, |T i j - S i j| ≤ e

variable {T S U V : Matrix (Fin 4) (Fin 4) ℝ} {d : ℕ} {w : Fin d → ℝ}
  {r e z c C a : ℝ}

theorem SharedStep.signed (h : SharedStep r e T S) (hd : 128 ≤ d)
    (hc : 0 < c) (hC : 0 < C) (hw : ∀ j, c ≤ w j) (hw' : ∀ j, |w j| ≤ C)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 16) (he : 0 ≤ e)
    {b f : ℝ} (hb : b ^ 2 = 1) (hf : f ^ 2 = 1) (u v : ℝ) :
    |gramCosine w T u v - gramCosine w S u v -
      gramCosineSlope w sharedReference u v (signCov (sharedSigns b f) (T - S))| ≤
      gramPairConstant c C * d * r * e * (1 + u ^ 2)⁻¹ * (1 + v ^ 2)⁻¹ := by
  have hp := sharedSigns_sq hb hf
  have hh := sharedSigns_preserve hb hf
  have hi := gramCosine_taylor sharedReference_gram hd hc hC hw hw' hr hr'
    (h.second.sign hp hh) (h.first.sign hp hh) he
    (fun i j ↦ (abs_signCov_sub hp T S i j).trans_le (h.change i j)) u v
  rw [gramCosine_sign w hp h.first.1, gramCosine_sign w hp h.second.1, ← map_sub] at hi
  exact hi

theorem sharedCosine_change (hd : 128 ≤ d) (hc : 0 < c) (hC : 0 < C)
    (hw : ∀ j, c ≤ w j) (hw' : ∀ j, |w j| ≤ C)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 16) (he : 0 ≤ e)
    (h : SharedStep r e T S) (g : SharedStep r e U V)
    (hm : SharedMixed (T - S - (U - V)) z) (u v : ℝ) :
    |gramCosine w T u v - gramCosine w S u v - (gramCosine w U u v - gramCosine w V u v) -
      z * gramCosineSlope w sharedReference u v (sharedReference - 1)| ≤
      2 * gramPairConstant c C * d * r * e * (1 + u ^ 2)⁻¹ * (1 + v ^ 2)⁻¹ := by
  refine hm.average _ fun b f hb hf ↦ ?_
  rw [map_sub (signCov _), map_sub, sub_sub_sub_comm]
  exact ((abs_sub _ _).trans (add_le_add
    (h.signed hd hc hC hw hw' hr hr' he hb hf u v)
    (g.signed hd hc hC hw hw' hr hr' he hb hf u v))).trans_eq (by ring)

noncomputable def gramSquare (w : Fin d → ℝ) (a : ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ) :=
  openSquareProb (centeredArrayLaw (Fin d) T) (gramComponent w 0 1) (gramComponent w 2 3) a

theorem rectangleTest_gramSquare (ha : 0 < a) (hT : T.PosSemidef) (w : Fin d → ℝ) :
    RectangleTest a (gramCosine w T) (gramSquare w a T) := by
  have := centeredArrayLaw_probability (Fin d) T
  rw [gramCosine_eq hT]
  exact rectangleTest_cosinePair (measurable_gramComponent _ _ _)
    (measurable_gramComponent _ _ _) ha

/-- The coefficient is fixed before the endpoints or either perturbation size is chosen. -/
theorem sharedGramSquare_change (hd : 128 ≤ d) (hc : 0 < c) (hC : 0 < C)
    (hw : ∀ j, c ≤ w j) (hw' : ∀ j, |w j| ≤ C) (ha : 0 < a) :
    ∃ χ : ℝ, |χ| ≤ rectangleCost a * (gramChordConstant c C * d) ∧
      ∀ {r e z : ℝ} {T S U V : Matrix (Fin 4) (Fin 4) ℝ},
        0 ≤ r → r ≤ 1 / 16 → 0 ≤ e → SharedStep r e T S → SharedStep r e U V →
        SharedMixed (T - S - (U - V)) z →
        |gramSquare w a T - gramSquare w a S - (gramSquare w a U - gramSquare w a V) -
          z * χ| ≤ rectangleCost a * (2 * gramPairConstant c C * d * r * e) := by
  have hp := gramChordConstant_nonneg c C
  obtain ⟨χ,hχ,h⟩ := rectangle_comparison
    (g := fun u v ↦ gramCosineSlope w sharedReference u v (sharedReference - 1))
    ha.le (mul_nonneg hp (Nat.cast_nonneg d))
    (measurable_gramCosineSlope sharedReference_gram hd hc hC hw hw' sharedReference_identity)
    (gramCosineSlope_bound sharedReference_gram hd hc hC hw hw' sharedReference_identity)
  refine ⟨χ,hχ,?_⟩
  intro r e z T S U V hr hr' he h1 h2 hz
  have hT := (rectangleTest_gramSquare ha h1.first.1 w).sub
    (rectangleTest_gramSquare ha h1.second.1 w) ha.le
  have hU := (rectangleTest_gramSquare ha h2.first.1 w).sub
    (rectangleTest_gramSquare ha h2.second.1 w) ha.le
  have := gramPairConstant_nonneg c C
  exact h (hT.sub hU ha.le) (by positivity) (sharedCosine_change hd hc hC hw hw' hr hr' he h1 h2 hz)

end TMO
