/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.RarePairs.NullScreening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Screening remainder outside the small projection event

The unit bound controls the probability difference. The geometric
scale grows at most linearly in the entry perturbation.
-/

@[expose] public section
open Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

theorem Model.projected_scale_upper (hv : M.smallCentering) (i k : Fin n) (Y : Data n d) :
    ψ (M.projectedCov (primary Y)) i k ≤ 2 + M.R i k Y := by
  obtain ⟨hi,hk⟩ := M.projected_diagonal i k Y
  have hv' : M.D ≤ 1 / 2 := hv
  have hr := M.R_nonneg i k Y
  unfold ψ
  rw [Real.sqrt_le_left (by positivity), sq]
  exact mul_le_mul (by linarith [(abs_le.mp hi).2]) (by linarith [(abs_le.mp hk).2])
    ((M.projected_psd _).diag_nonneg (i := k)) (by positivity)

theorem Model.outside_scale_change (hv : M.smallCentering) (i k : Fin n) (Y : Data n d)
    (hr : 1 / 8 < M.R i k Y) : |M.Δψ i k Y| ≤ 17 * M.R i k Y := by
  have hh := M.projected_scale_upper hv i k Y
  have hs := M.oracle_scale_close hv i k
  have hu : M.D ≤ 1 / 2 := hv
  have hp : 0 ≤ ψ (M.projectedCov (primary Y)) i k := sqrt_nonneg _
  have hq : 0 ≤ ψ M.centeredCov i k := sqrt_nonneg _
  unfold Δψ
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hs).2]

theorem Model.outside_remainder (hv : M.smallCentering) (i k : Fin n) (δ : ℝ)
    (Y : Data n d) (hr : 1 / 8 < M.R i k Y) :
    |M.HRemainder i k δ Y| ≤ 1 + (17 * |M.β δ|) * M.R i k Y := by
  unfold HRemainder
  refine (abs_sub _ _).trans (add_le_add (M.abs_change_H i k δ Y) ?_)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (M.outside_scale_change hv i k Y hr)
    (abs_nonneg _)).trans_eq (by ring)

end TMO
