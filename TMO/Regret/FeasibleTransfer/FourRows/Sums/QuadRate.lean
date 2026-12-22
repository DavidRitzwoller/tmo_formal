/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Sums.QuadRemainder
public import TMO.Regret.FeasibleTransfer.FourRows.Sums.PositionalSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averaging the first three powers in a four-row error
-/

@[expose] public section
open ELU
namespace TMO

variable {I : Type*} [DecidableEq I] {w : I → I → ℝ} {r : ℝ} {i j k l : I}

theorem quadRemainder_local (hw : ∀ i k, 0 ≤ w i k) (hr : 0 ≤ r) (i j k l : I) :
    ((quadCross w i j k l + 3 * r) * (quadWithin w i j k l + 3 * r) +
      quadInteraction w i j k l) * (3 * r) ≤ 27 * quadRemainder w i j k l r := by
  have h1 := quadWithin_nonneg hw i j k l
  have h2 := quadCross_nonneg hw i j k l
  have h3 := quadInteraction_nonneg hw i j k l
  have h4 := excludedPair_nonneg (0 : I → I → ℝ) i j k l
  have h5 := quadCross_nonneg (offWeight_nonneg hw) i j k l
  have h6 := quadCross_nonneg
    (offWeight_nonneg (w := (1 : I → I → ℝ)) (fun _ _ ↦ zero_le_one)) i j k l
  unfold quadRemainder quadLinear quadQuadratic
  linarith only [mul_nonneg (mul_nonneg h1 h2) hr, mul_nonneg h3 hr,
    mul_nonneg (mul_nonneg h4 h5) hr, mul_nonneg h1 (sq_nonneg r),
    mul_nonneg h2 (sq_nonneg r), mul_nonneg (mul_nonneg h4 h6) (sq_nonneg r)]

theorem quadRemainder_repeated (hw : ∀ i k, 0 ≤ w i k) (hr : 0 ≤ r)
    (hd : ¬ fourDistinct i j k l) :
    quadCross (offWeight w) i j k l * r + quadCross (offWeight 1) i j k l * r ^ 2 ≤
      quadRemainder w i j k l r := by
  have h1 := quadWithin_nonneg hw i j k l
  have h2 := quadCross_nonneg hw i j k l
  have h3 := quadInteraction_nonneg hw i j k l
  have h4 : excludedPair 0 i j k l = 1 := by simp [excludedPair, disjointZeros, hd]
  unfold quadRemainder quadLinear quadQuadratic
  rw [h4]
  linarith only [mul_nonneg (mul_nonneg h1 h2) hr, mul_nonneg h3 hr,
    mul_nonneg h1 (sq_nonneg r), mul_nonneg h2 (sq_nonneg r), pow_nonneg hr 3]

noncomputable def quadMomentFactor (B : ℝ) (U : ℕ → ℝ) :=
  40 * B ^ 2 * U 1 + 26 * B * U 2 + U 3

variable [Fintype I] [Nonempty I] {B V C : ℝ} {U : ℕ → ℝ}
  {f : I → I → I → I → ℝ}

theorem quadAverage_moment_rate (hw : ∀ i k, 0 ≤ w i k) (hs : ∀ i k, w i k = w k i)
    (hr : ∀ i, (∑ k, w i k) ≤ Fintype.card I * (B * V))
    (hb : (Fintype.card I : ℝ)⁻¹ ≤ B * V)
    (hv : 0 ≤ V) (hc : 0 ≤ C) (hu : ∀ m, 0 ≤ U m)
    (hf : ∀ i j k l, f i j k l ≤ C *
      (U 1 * V * quadLinear w i j k l + U 2 * V ^ 2 * quadQuadratic w i j k l + U 3 * V ^ 3)) :
    quadAverage f ≤ C * quadMomentFactor B U * V ^ 3 := by
  refine (quadAverage_mono hf).trans ?_
  rw [quadAverage_scale, quadAverage_add, quadAverage_add, quadAverage_scale,
    quadAverage_scale, quadAverage_const]
  have h1 := mul_le_mul_of_nonneg_left (quadLinear_average hw hs hr hb) (mul_nonneg (hu 1) hv)
  have h2 := mul_le_mul_of_nonneg_left (quadQuadratic_average hr hb)
    (mul_nonneg (hu 2) (sq_nonneg V))
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) le_rfl) hc).trans_eq ?_
  unfold quadMomentFactor
  ring

end TMO
