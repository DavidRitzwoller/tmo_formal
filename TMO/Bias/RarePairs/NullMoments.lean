/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.RarePairs.RareReference
public import ELU.Analysis.Series.WeightedLocalBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating the null-pair remainder

The primary product and the entry change are dependent. Keep their
joint weighted moments at every order, including order zero.
-/

@[expose] public section
open MeasureTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η δ : ℝ} (M : Model b n d s)

theorem Model.weighted_R_all (i k : Fin n) (m : ℕ) :
    (∫ Y, |primaryProduct i k Y| * M.R i k Y ^ m ∂M.P) ≤
      √3 * b.C ^ 2 * (M.perturbationSize * m) ^ m := by
  by_cases hm : m = 0
  · simpa only [hm, pow_zero, mul_one] using M.weighted_zero i k
  exact (M.weighted_R i k (Nat.pos_of_ne_zero hm)).trans_eq (by
    rw [perturbationSize, mul_right_comm (3 * b.momentConstant) M.V])

/-- A common constant for the deterministic and random quadratic terms.
Use t = 1 for the stated auxiliary bound and t = 2C+1 for the Taylor estimate. -/
noncomputable def Bounds.exponentialConstant (b : Bounds) (t : ℝ) : ℝ :=
  2 * (t ^ 2 * (√3 * b.C ^ 2) + 4 * exp 2 * (√3 * b.C ^ 2) * (3 * b.momentConstant) ^ 2)

theorem Bounds.exponentialConstant_nonneg (b : Bounds) (t : ℝ) :
    0 ≤ b.exponentialConstant t := by unfold exponentialConstant; positivity

theorem Model.exponentialConstant_eq (t : ℝ) :
    2 * ((t * M.V) ^ 2 * (√3 * b.C ^ 2) +
      4 * exp 2 * (√3 * b.C ^ 2) * M.perturbationSize ^ 2) =
      b.exponentialConstant t * M.V ^ 2 := by
  unfold perturbationSize Bounds.exponentialConstant
  ring

/-- Part (iii) of `lem: rare null pair screening`, allowing any fixed
multiple of the target variance inside the quadratic term. -/
theorem Model.weighted_exponential (h : CorrectionRegime M) (i k : Fin n) (t : ℝ) :
    (∫ Y, |primaryProduct i k Y| * ((t * M.V) ^ 2 + M.R i k Y ^ 2) *
          exp (32 * M.level * M.R i k Y) ∂M.P) ≤
      b.exponentialConstant t * M.V ^ 2 := by
  have hl : 0 < M.level := lt_of_lt_of_le zero_lt_one (M.level_one h.log)
  exact (weighted_exponential_remainder (M.allMoments_primaryProduct i k).abs
    (M.allMoments_R i k) (fun _ ↦ abs_nonneg _) (M.R_nonneg i k)
    (by positivity : 0 ≤ √3 * b.C ^ 2) M.perturbationSize_pos.le
    (by positivity : 0 ≤ 32 * M.level) h.series (t * M.V) (M.weighted_R_all i k)).2.trans_eq
      (M.exponentialConstant_eq t)

/-- Weighted expectation before simplifying constants and powers of the target. -/
theorem Model.null_pair_raw (h : CorrectionRegime M) (hη : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) (i k : Fin n) (hn : M.units.mat i k = 0) :
    (∫ Y, |primaryProduct i k Y| * |M.HRemainder i k δ Y| ∂M.P) ≤
      16512 * exp 1 * (3 * M.V ^ η * exp 1) * M.level ^ 2 *
        (b.exponentialConstant (2 * b.C + 1) * M.V ^ 2) +
      ((1 / (1 / 8) + 17 * |M.β δ|) / (1 / 8) ^ 2) *
        (√3 * b.C ^ 2 * (M.perturbationSize * 3) ^ 3) := by
  have hl : 0 < M.level := lt_of_lt_of_le zero_lt_one (M.level_one h.log)
  have hv := M.target_pos
  rw [← M.exponentialConstant_eq (2 * b.C + 1)]
  exact weighted_local_bound (M.allMoments_primaryProduct i k).abs (M.allMoments_R i k)
    (fun _ ↦ abs_nonneg _) (M.R_nonneg i k) (by positivity : 0 ≤ √3 * b.C ^ 2)
    M.perturbationSize_pos.le (by positivity : 0 ≤ 32 * M.level) h.series
    (M.weighted_R_all i k) (by norm_num : (0 : ℝ) < 1 / 8) zero_le_one
    (by positivity : 0 ≤ 17 * |M.β δ|)
    (by positivity : 0 ≤ 16512 * exp 1 * (3 * M.V ^ η * exp 1) * M.level ^ 2)
    (M.rare_remainder h hη hδ i k hn) (M.outside_remainder h.small i k δ)

end TMO
