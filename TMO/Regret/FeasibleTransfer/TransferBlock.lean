/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.TransferLoad
import Mathlib.Tactic.Ring

/-!
# A simultaneous bound on the rows in two selections

The maximum includes the original unit covariance and all mixed
changes. Repetition of any of the four indices is permitted.
-/

@[expose] public section
open MeasureTheory Matrix Finset ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

noncomputable def Model.loadMax (i j k l : Fin n) (Y : Data n d) :=
  finiteAbsMax fun a : pairRows i j k l ↦ M.rowLoad a Y

theorem Model.le_loadMax {i j k l a : Fin n} (ha : a ∈ pairRows i j k l) (Y : Data n d) :
    M.rowLoad a Y ≤ M.loadMax i j k l Y :=
  (le_abs_self _).trans
    (abs_le_finiteAbsMax (fun z : pairRows i j k l ↦ M.rowLoad z Y) ⟨a, ha⟩)

theorem Model.loadMax_lower (i j k l : Fin n) (Y : Data n d) : M.V ≤ M.loadMax i j k l Y :=
  (M.target_le_load i Y).trans (M.le_loadMax (by simp [pairRows]) Y)

theorem Model.loadMax_removal {i j k l a u : Fin n}
    (ha : a ∈ pairRows i j k l) (hu : u ∈ pairRows i j k l) (Y : Data n d) :
    RemovalBound M.units.mat (projection (primary Y)) a u (M.loadMax i j k l Y) :=
  M.removal a u Y (M.le_loadMax ha Y) (M.le_loadMax hu Y)

theorem Model.loadMax_moments (i j k l : Fin n) : AllMoments M.P (M.loadMax i j k l) := by
  let : Nonempty (pairRows i j k l) := ⟨i, by simp [pairRows]⟩
  exact allMoments_finiteAbsMax (X := fun Y (a : pairRows i j k l) ↦ M.rowLoad a Y)
    (fun a ↦ (M.rowLoad_moments a (m := 1) one_pos).1)

/-- Coefficient at each fixed moment order. -/
noncomputable def Bounds.loadMoment (b : Bounds) (m : ℕ) :=
  4 * (4 * b.C ^ 2) ^ 2 * (b.loadConstant * m) ^ m

theorem Bounds.loadMoment_nonneg (b : Bounds) (m : ℕ) : 0 ≤ b.loadMoment m := by
  have := b.loadConstant_pos
  unfold loadMoment
  positivity

theorem Model.weighted_loadMax (i j k l : Fin n) (m : ℕ) :
    (∫ Y, |primaryFourth i j k l Y| * M.loadMax i j k l Y ^ m ∂M.P) ≤
      b.loadMoment m * M.V ^ m := by
  let : Nonempty (pairRows i j k l) := ⟨i, by simp [pairRows]⟩
  have hw := M.primaryFourth_moments i j k l
  have hm := M.primaryFourth_norm i j k l
  have hb (a : pairRows i j k l) :
      (∫ Y, |primaryFourth i j k l Y| * |M.rowLoad a Y| ^ m ∂M.P) ≤
        (4 * b.C ^ 2) ^ 2 * (b.loadConstant * M.V * m) ^ m := by
    rcases eq_or_ne m 0 with h | h
    · subst m
      simpa only [pow_zero, mul_one] using
        (integral_abs_le_lpNorm_two (hw 2 (by simp))).trans hm
    obtain ⟨ha,hr⟩ := M.rowLoad_moments a (Nat.pos_of_ne_zero h)
    refine (weighted_power_le (hw 2 (by simp)) ha (Nat.pos_of_ne_zero h)).trans ?_
    exact mul_le_mul hm (pow_le_pow_left₀ lpNorm_nonneg hr _)
      (pow_nonneg lpNorm_nonneg _) (sq_nonneg _)
  have h0 := weighted_finiteAbsMax hw.abs (fun _ ↦ abs_nonneg _)
    (X := fun Y (a : pairRows i j k l) ↦ M.rowLoad a Y)
    (fun a ↦ (M.rowLoad_moments a (m := 1) one_pos).1) m hb
  have hc : (Fintype.card (pairRows i j k l) : ℝ) ≤ 4 := by
    rw [Fintype.card_coe]
    exact_mod_cast pairRows_card i j k l
  have := M.target_pos
  have := b.loadConstant_pos
  refine h0.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
  unfold Bounds.loadMoment
  rw [mul_right_comm b.loadConstant M.V, mul_pow (b.loadConstant * m)]
  ring

end TMO
