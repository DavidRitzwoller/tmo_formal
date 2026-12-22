/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.TransferTripleCost
public import TMO.Regret.FeasibleTransfer.ThreeRows.TransferTripleSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Three distinct rows in the fixed-bank variance bound
-/

@[expose] public section
open ELU Real Filter
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {δ : ℝ}

noncomputable def Bounds.transferTriple (b : Bounds) :=
  4 * (3 * b.C ^ 2 * b.loadMoment 1 / b.c ^ 2 + b.loadMoment 2 / b.c) *
    b.transferTripleConstant

theorem Bounds.transferTriple_nonneg (b : Bounds) : 0 ≤ b.transferTriple := by
  have := b.lower
  have := b.loadMoment_nonneg 1
  have := b.loadMoment_nonneg 2
  have := b.transferTripleConstant_nonneg
  unfold transferTriple
  positivity

/-- Ordered triples, including both orders within each pair. -/
theorem Model.transfer_triple_bound (h : TransferRegime M) (hd : 128 ≤ d)
    (hδ : M.thresholdSize δ) :
    |quadPart threeRows (M.changeMean δ)| ≤ b.transferTriple * (M.V * M.regretRate) ^ 2 := by
  let F := M.transferTripleFactor δ * M.V
  let G := b.transferTripleConstant * M.regretRate ^ 2
  have hf : F ≤ G := M.transferTriple_rate h hδ
  have hF : 0 ≤ F := mul_nonneg (M.transferTripleFactor_nonneg h δ) M.target_pos.le
  have hn := M.n_pos
  have hc := b.lower
  have h1 := b.loadMoment_nonneg 1
  have h2 := b.loadMoment_nonneg 2
  have hv := M.target_pos
  refine (M.transfer_three_sum h hd δ).trans ?_
  calc
    _ = 4 * (3 * b.C ^ 2 * b.loadMoment 1 * (1 / (n : ℝ)) ^ 2 +
          b.loadMoment 2 * M.V * (1 / (n : ℝ))) * F := by
      unfold F
      field_simp
    _ ≤ 4 * (3 * b.C ^ 2 * b.loadMoment 1 * (M.V / b.c) ^ 2 +
          b.loadMoment 2 * M.V * (M.V / b.c)) * G := by
      have hG := hF.trans hf
      have hn' := M.inv_n_target
      gcongr
    _ = _ := by
      unfold G Bounds.transferTriple
      ring

end TMO
