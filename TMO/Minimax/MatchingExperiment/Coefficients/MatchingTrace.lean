/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Permutations.UniformMatching
public import ELU.Algebra.Permutations.PairedWords
import Mathlib.Tactic.FieldSimp

/-!
# The first matching coefficient after centering

The mean quadratic form on centered inputs is a scalar multiple
of the trace functional on words of length two.
-/

@[expose] public section
open Finset Real
open scoped BigOperators
open ELU
namespace TMO

variable {I D : Type*}

def doubleLetter (I : Type*) : I ↪ (Fin (1 + 1) → I) where
  toFun x _ := x
  inj' _ _ h := congrFun h 0

variable [Fintype I] [Fintype D]

noncomputable def matchTrace : WordSpace (D × I) (1 + 1) →ₗ[ℝ] ℝ where
  toFun u := -(√2 / (2 * (Fintype.card I - 1 : ℝ))) * ∑ x, u (doubleLetter _ x)
  map_add' u v := by simp only [PiLp.add_apply, sum_add_distrib, mul_add]
  map_smul' c u := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    exact mul_left_comm _ _ _

theorem matchTrace_pure (t : D × I → ℝ) :
    matchTrace (purePower t (1 + 1)) = -(∑ x, t x ^ 2) / (2 * (Fintype.card I - 1)) := by
  have h : ((1 + 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  have hx (x : D × I) : purePower t (1 + 1) (doubleLetter _ x) = t x ^ 2 / √2 := by
    change (∏ _ : Fin (1 + 1), t x) / √((1 + 1).factorial : ℝ) = _
    rw [prod_const, card_univ, Fintype.card_fin, h]
  simp only [matchTrace, LinearMap.coe_mk, AddHom.coe_mk, hx, ← Finset.sum_div]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hp : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp

theorem matchTrace_bound (hn : 1 < Fintype.card I) (u : WordSpace (D × I) (1 + 1)) :
    |matchTrace u| ≤ √((Fintype.card D : ℝ) * Fintype.card I) / (Fintype.card I - 1) * ‖u‖ := by
  have h : 0 < (Fintype.card I : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast hn)
  have ht := weighted_word_sq u (doubleLetter _) (fun _ ↦ 1)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_prod,
    Nat.cast_mul] at ht
  have hb : |∑ x, u (doubleLetter _ x)| ≤ √((Fintype.card D : ℝ) * Fintype.card I) * ‖u‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  have hs : √2 ≤ (2 : ℝ) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [matchTrace, LinearMap.coe_mk, AddHom.coe_mk, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  refine (mul_le_mul (div_le_div_of_nonneg_right hs (by positivity)) hb (abs_nonneg _)
    (by positivity)).trans_eq ?_
  field_simp

theorem matchTrace_mean (R : Type*) [Fintype R] [DecidableEq R] [DecidableEq I]
    [Nonempty (Pairing R I)] (t : D × I → ℝ) (ht : ∀ d, ∑ i, t (d, i) = 0) :
    matchTrace (purePower t (1 + 1)) = (𝔼 e : Pairing R I, matchForm e t) / (1 : ℕ).factorial := by
  rw [matchTrace_pure, matchForm_center_mean R t ht]
  simp

end TMO
