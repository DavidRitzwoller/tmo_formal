/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.TransferEndpoint
public import TMO.Regret.FeasibleTransfer.ThreeRows.TransferThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The common-row Fourier cost on the fixed grid
-/

@[expose] public section
open ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {M : Model b n d s} {δ : ℝ}

noncomputable def Bounds.sharedConstant (b : Bounds) :=
  rectangleCost 0 * (16 * b.C ^ 2 + 2) *
    (gramChordConstant b.c b.C + 2 * gramPairConstant b.c b.C) + 1152 ^ 2

theorem Bounds.sharedConstant_nonneg (b : Bounds) : 0 ≤ b.sharedConstant := by
  have := gramChordConstant_nonneg b.c b.C
  have := gramPairConstant_nonneg b.c b.C
  have := rectangleCost_nonneg 0
  unfold sharedConstant
  positivity

theorem Model.thresholdSize.cost (hδ : M.thresholdSize δ) (h : TransferRegime M) :
    sharedCost b.c b.C d δ ≤ b.sharedConstant * (log M.V⁻¹ * d) := by
  have hr : rectangleCost (δ * √d) ≤ rectangleCost 0 * ((16 * b.C ^ 2 + 2) * log M.V⁻¹) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hδ (rectangleCost_nonneg 0))
    unfold rectangleCost fejerRatio
    ring
  have hp := gramChordConstant_nonneg b.c b.C
  have hq := gramPairConstant_nonneg b.c b.C
  unfold sharedCost sharedGramCost
  have ht := mul_le_mul_of_nonneg_right hr
    (by positivity : 0 ≤ gramChordConstant b.c b.C + 2 * gramPairConstant b.c b.C)
  rw [← mul_assoc b.sharedConstant]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg d)
  unfold Bounds.sharedConstant
  linarith only [ht, h.log]

noncomputable def Bounds.transferTripleConstant (b : Bounds) :=
  96 * (b.transferConstant + b.sharedConstant)

theorem Bounds.transferTripleConstant_nonneg (b : Bounds) : 0 ≤ b.transferTripleConstant :=
  mul_nonneg (by norm_num) (add_nonneg b.transferConstant_pos.le b.sharedConstant_nonneg)

theorem Model.transferTriple_rate (M : Model b n d s) (h : TransferRegime M)
    (hδ : M.thresholdSize δ) :
    M.transferTripleFactor δ * M.V ≤ b.transferTripleConstant * M.regretRate ^ 2 := by
  have hp := M.target_pos
  have hl := h.log
  have hd : (log M.V⁻¹ * d) * M.V ≤ M.regretRate ^ 2 := by
    rw [mul_comm (log M.V⁻¹), mul_right_comm]
    have ht : log M.V⁻¹ ≤ log M.V⁻¹ ^ 3 := by
      simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ 3)
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (M.regret_controls hl).2.1
  have hs : sharedCost b.c b.C d δ * M.V ≤ b.sharedConstant * M.regretRate ^ 2 :=
    (mul_le_mul_of_nonneg_right (hδ.cost h) hp.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd b.sharedConstant_nonneg)
  unfold transferTripleFactor Bounds.transferTripleConstant
  linarith only [hs, M.transfer_factor_rate h]

end TMO
