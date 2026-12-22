/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.Clipping.ClippedCovariance
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Weighted local perturbation moments for the four covariance classes
-/

@[expose] public section
open MeasureTheory ELU Real
open scoped ENNReal
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

abbrev BlockIndex (i j k l : Fin n) := (pairRows i j k l) × (pairRows i j k l)

theorem blockIndex_nonempty (i j k l : Fin n) : Nonempty (BlockIndex i j k l) :=
  ⟨⟨i, by simp [pairRows]⟩, ⟨j, by simp [pairRows]⟩⟩

theorem blockIndex_card (i j k l : Fin n) :
    (Fintype.card (BlockIndex i j k l) : ℝ) ≤ 16 := by
  rw [Fintype.card_prod, Fintype.card_coe]
  have h := pairRows_card i j k l
  exact_mod_cast Nat.mul_le_mul h h

/-- Raw perturbations indexed by the entries of the block. -/
noncomputable def Model.blockEntry (i j k l : Fin n) (Y : Data n d) (a : BlockIndex i j k l) :
    ℝ := M.entryChange a.1 a.2 Y

/-- The maximum absolute perturbation after clipping. -/
noncomputable def Model.blockDelta (i j k l : Fin n) (Y : Data n d) : ℝ :=
  finiteAbsMax fun a ↦ clipIncrement b.clipRadius (M.blockEntry i j k l Y a)

theorem Model.blockDelta_nonneg (i j k l : Fin n) (Y : Data n d) :
    0 ≤ M.blockDelta i j k l Y := by
  let := blockIndex_nonempty i j k l
  exact finiteAbsMax_nonneg _

theorem Model.le_blockDelta (i j k l : Fin n) (Y : Data n d) (a u : pairRows i j k l) :
    |M.clippedCov Y a u - M.centeredCov a u| ≤ M.blockDelta i j k l Y := by
  rw [M.clipped_diff]
  exact abs_le_finiteAbsMax (fun z ↦ clipIncrement b.clipRadius (M.blockEntry i j k l Y z)) (a,u)

theorem Model.blockDelta_le (i j k l : Fin n) (Y : Data n d) :
    M.blockDelta i j k l Y ≤ b.clipRadius := by
  let := blockIndex_nonempty i j k l
  exact ciSup_le fun _ ↦ abs_clipIncrement_le b.clipRadius_pos.le _

theorem Model.blockDelta_moments (i j k l : Fin n) : AllMoments M.P (M.blockDelta i j k l) := by
  let := blockIndex_nonempty i j k l
  exact allMoments_finiteAbsMax
    (X := fun Y a ↦ clipIncrement b.clipRadius (M.blockEntry i j k l Y a))
    (fun a ↦ (M.allMoments_entryChange a.1 a.2).clip _)

/-- Cauchy–Schwarz and the two fourth moment bounds. -/
theorem Model.primaryFourth_norm (i j k l : Fin n) :
    lpNorm (primaryFourth i j k l) 2 M.P ≤ (4 * b.C ^ 2) ^ 2 := by
  have ht := lpNorm_mul_double (p := 2)
    (M.allMoments_primaryProduct i j _ (by norm_num))
    (M.allMoments_primaryProduct k l _ (by norm_num))
  rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num] at ht
  rw [sq (4 * b.C ^ 2)]
  exact ht.trans (mul_le_mul (M.primary_product_fourth i j) (M.primary_product_fourth k l)
    lpNorm_nonneg (by positivity))

theorem Model.weighted_fourth_entry (i j k l u v : Fin n) {m : ℕ} (hm : 0 < m) :
    (∫ Y, |primaryFourth i j k l Y| * |M.entryChange u v Y| ^ m ∂M.P) ≤
      (4 * b.C ^ 2) ^ 2 * (b.momentConstant * m * M.V) ^ m := by
  have ht := weighted_power_le (M.primaryFourth_moments i j k l 2 (by simp))
    (M.allMoments_entryChange u v) hm
  exact ht.trans (mul_le_mul (M.primaryFourth_norm i j k l)
    (pow_le_pow_left₀ lpNorm_nonneg (M.projection_moments u v hm).2 _)
    (pow_nonneg lpNorm_nonneg _)
    (by positivity))

theorem Model.weighted_block (i j k l : Fin n) (m : ℕ) :
    (∫ Y, |primaryFourth i j k l Y| * M.blockDelta i j k l Y ^ m ∂M.P) ≤
      16 * (4 * b.C ^ 2) ^ 2 * (b.momentConstant * M.V * m) ^ m := by
  let := blockIndex_nonempty i j k l
  have ht := weighted_block_moments (M.primaryFourth_moments i j k l)
    (M.primaryFourth_norm i j k l) (X := M.blockEntry i j k l)
    (fun a ↦ M.allMoments_entryChange a.1 a.2) (K := b.momentConstant * M.V)
    (fun a m hm ↦ (M.projection_moments a.1 a.2 hm).2.trans_eq (by ring)) b.clipRadius m
  have := b.momentConstant_pos
  have := M.target_pos
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (blockIndex_card i j k l) (sq_nonneg _)) (by positivity))

/-- Display `eq: feasible class weighted local perturbation moments` with
the exponent parameter left explicit for each application. -/
theorem Model.weighted_block_exp (i j k l : Fin n) (q : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hs : 2 ^ q * exp 1 * (b.momentConstant * M.V) * t ≤ 1 / 2) :
    Integrable (fun Y ↦ |primaryFourth i j k l Y| * M.blockDelta i j k l Y ^ q *
      exp (t * M.blockDelta i j k l Y)) M.P ∧
    (∫ Y, |primaryFourth i j k l Y| * M.blockDelta i j k l Y ^ q *
      exp (t * M.blockDelta i j k l Y) ∂M.P) ≤
      2 * (((q : ℝ) + 1) ^ q * exp q * (16 * (4 * b.C ^ 2) ^ 2) *
        (b.momentConstant * M.V) ^ q) :=
  weighted_shifted_exp (M.primaryFourth_moments i j k l).abs (M.blockDelta_moments i j k l)
    (fun _ ↦ abs_nonneg _) (M.blockDelta_nonneg i j k l) (by positivity)
    (mul_nonneg b.momentConstant_pos.le M.target_pos.le) ht q hs (M.weighted_block i j k l)

end TMO
