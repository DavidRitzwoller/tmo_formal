/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Clipping.ClippedGramEntry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Local, repeated and exceptional contributions of the four rows
-/

@[expose] public section
open Matrix Finset
open ELU
namespace TMO

variable {I : Type*} [Fintype I] [DecidableEq I] {c r : ℝ} {d : ℕ}
  {A P : Matrix I I ℝ} {L : I → ℝ} {i j k l : I}

theorem GramLocal.repeated (h : GramLocal A P L c) (hr : FourLoads L i j k l r)
    (hd : ¬ fourDistinct i j k l) (w : Fin d → ℝ) (δ : ℝ) :
    |positionalSum (clippedGramEntry w δ A P L c) i j k l| ≤
      gramEntryFactor c * quadRemainder (fun u v ↦ |A u v|) i j k l r := by
  have hu := (h.nonneg _).trans (hr.left 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (quadRemainder_repeated (fun u v ↦ abs_nonneg (A u v)) hu hd) (gramEntryFactor_nonneg h.pos))
  rw [quadCross_eq, quadCross_eq, Finset.sum_mul, Finset.sum_mul, ← sum_add_distrib, Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ ↦
    h.entry_bound (hr.left p.1) (hr.right p.2) w δ p)

theorem GramLocal.regular (h : GramLocal A P L c) (hr : FourLoads L i j k l r)
    (hs : r ≤ c / 192) (hd : fourDistinct i j k l) (hn : 1 ≤ d) (w : Fin d → ℝ) (δ : ℝ) :
    |gramDifference w δ A P ![i,j,k,l] -
      positionalSum (clippedGramEntry w δ A P L c) i j k l| ≤
      27 * pairRectangleFactor (c / 4) (1 + c / 256) * d *
        quadRemainder (fun u v ↦ |A u v|) i j k l r := by
  have hu := (h.nonneg _).trans (hr.left 0)
  have s := h.scale hu hs
  rw [clippedGramEntry_sum hr hd hs]
  have hx := (h.removed hr).rectangle s hn (h.lower.posDef h.pos).posSemidef h.unit
    (h.four_lower hd) w δ
  have hq := quadRemainder_local (fun u v ↦ abs_nonneg (A u v)) hu i j k l
  have hg := pairRectangleFactor_nonneg s.pos s.ray
  rw [mul_assoc (_ * (d : ℝ))] at hx
  refine hx.trans ((mul_le_mul_of_nonneg_left hq (mul_nonneg hg (Nat.cast_nonneg d))).trans_eq ?_)
  ring

theorem GramLocal.exceptional (h : GramLocal A P L c) (hs : c / 192 ≤ r)
    (i j k l : I) (w : Fin d → ℝ) (δ : ℝ) :
    |gramDifference w δ A P ![i,j,k,l] -
      positionalSum (clippedGramEntry w δ A P L c) i j k l| ≤
      20 * (192 / c) ^ 3 * quadRemainder (fun u v ↦ |A u v|) i j k l r := by
  have hc := h.pos
  have hr : 0 ≤ r := (by positivity : 0 ≤ c / 192).trans hs
  have h1 := gramDifference_abs w δ A P ![i,j,k,l]
  have h2 := positionalSum_uniform (clippedGramEntry_abs w δ A P L c) i j k l
  have h3 : 1 ≤ 192 / c * r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have h4 := pow_le_pow_left₀ zero_le_one h3 3
  rw [one_pow, mul_pow] at h4
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (quadRemainder_cube (fun u v ↦ abs_nonneg (A u v)) i j k l hr) (by positivity))
  linarith only [h4]

end TMO
