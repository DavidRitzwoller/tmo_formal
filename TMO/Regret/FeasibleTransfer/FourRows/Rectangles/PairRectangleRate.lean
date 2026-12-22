/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Rectangles.RectangleRate
public import TMO.Regret.FeasibleTransfer.FourRows.Rectangles.PairEnvelope
public import TMO.Regret.FeasibleTransfer.FourRows.Rectangles.PairRectangle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A dimension-uniform coefficient for the mixed covariance bound
-/

@[expose] public section
open Matrix Real MeasureTheory
open ELU
namespace TMO

variable {d : ℕ} {a t e m : ℝ} {U : PairMatrix}

theorem pair_noise_bound (hd : 1 ≤ d) (ha : 0 < a) (he : 0 ≤ e) :
    noiseSize d 2 (e / a) 1 ≤ (96 / a) * √d * e := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := Real.one_le_sqrt.mpr hd'
  have h2 : √((d : ℝ) * 2) ≤ 2 * √d := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by positivity)]
    linarith
  have h3 : quadraticLevel (d * 2) 1 ≤ 3 * √d := by
    simp only [quadraticLevel, Nat.cast_mul, Nat.cast_ofNat, mul_one]
    linarith
  unfold noiseSize
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  push_cast
  ring

noncomputable def pairMarginFactor (a t : ℝ) :=
  128 * exp 1 * crossConstant a t * (96 / a) + 256 * crossConstant a t / a

noncomputable def pairRectangleFactor (a t : ℝ) :=
  rectangleRateConstant (96 / a) (pairMarginFactor a t) (marginalRemainderConstant a)
    (crossConstant a t) (insertionConstant t⁻¹)

theorem pairMarginFactor_nonneg (ha : 0 < a) (ht : 1 < t) : 0 ≤ pairMarginFactor a t := by
  have := crossConstant_nonneg a ht
  unfold pairMarginFactor
  positivity

theorem pairRectangleFactor_nonneg (ha : 0 < a) (ht : 1 < t) :
    0 ≤ pairRectangleFactor a t :=
  rectangleRateConstant_nonneg (by positivity) (pairMarginFactor_nonneg ha ht)
    (marginalRemainderConstant_nonneg _) (crossConstant_nonneg a ht) (insertionConstant_nonneg _)

theorem pairMarginCost_le (hd : 1 ≤ d) (ha : 0 < a) (ht : 1 < t) (hm : 0 ≤ m) :
    pairMarginCost a t d m ≤ pairMarginFactor a t * √d * m := by
  have h := crossConstant_nonneg a ht
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := Real.one_le_sqrt.mpr hd'
  unfold pairMarginCost pairMarginFactor
  refine (add_le_add (mul_le_mul_of_nonneg_left (pair_noise_bound hd ha hm) (by positivity))
    (le_mul_of_one_le_right (by positivity) h1)).trans_eq ?_
  ring

theorem pairRectangleBound_le (s : PairScale a t e) (hd : 1 ≤ d) (hm : 0 ≤ m)
    (hq : crossSize U ≤ 4) (he : e ≤ 1) :
    pairRectangleBound a t d m e U ≤ pairRectangleFactor a t * d *
      ((crossSize U + e) * (m + e) + crossInteraction U) * e := by
  have h0 := s.pos
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h := rectangleRate_bound (show 0 ≤ 96 / a by positivity) (pairMarginFactor_nonneg h0 s.ray)
    (marginalRemainderConstant_nonneg a) (crossConstant_nonneg a s.ray)
    (insertionConstant_nonneg t⁻¹) (Real.one_le_sqrt.mpr hd') (crossSize_nonneg U) hq hm
    (crossInteraction_nonneg U) s.nonneg he
    (noiseSize_nonneg d 2 (div_nonneg s.nonneg h0.le) le_rfl)
    (pair_noise_bound hd h0 s.nonneg) (pairMarginCost_le hd h0 s.ray hm)
  rw [sq_sqrt (by positivity)] at h
  unfold pairRectangleBound pairIncrementBound
  rw [crossEnvelope_interaction U s.nonneg]
  exact h

end TMO
