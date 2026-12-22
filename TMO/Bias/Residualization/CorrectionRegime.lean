/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.RarePairs.NullOutside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite size conditions in the feasible bias bound

All numerical conditions used below follow from the one rate
restriction in Lemma 4.2 together with growth of the dimensions.
-/

@[expose] public section
open Real Filter
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)
  {T : Type*} {A : ModelArray b T} {l : Filter T} {η : ℝ}

/-- Scale in the second and higher moment bounds for the perturbation. -/
noncomputable def Model.perturbationSize : ℝ := 3 * b.momentConstant * M.V

theorem Model.perturbationSize_pos : 0 < M.perturbationSize := by
  have := b.momentConstant_pos
  have := M.target_pos
  unfold perturbationSize
  positivity

/-- Numerical bounds used in the finite calculation. -/
structure CorrectionRegime : Prop where
  outcomes : 1 ≤ d
  log : 1 ≤ Real.log M.V⁻¹
  centering : M.D ≤ 1 / 8
  transport : 32 * (M.D + 2 * M.perturbationSize) * M.level ≤ 1
  series : 4 * exp 1 * M.perturbationSize * (32 * M.level) ≤ 1 / 2

variable {M}

theorem CorrectionRegime.small (h : CorrectionRegime M) : M.smallCentering :=
  show M.D ≤ 1 / 2 by linarith [h.centering]

theorem CorrectionRegime.radius (h : CorrectionRegime M) :
    M.D + 2 * M.perturbationSize ≤ 1 / 4 := by
  have hp := M.perturbationSize_pos
  have hd := M.D_pos
  have ht := le_mul_of_one_le_right
    (show 0 ≤ 32 * (M.D + 2 * M.perturbationSize) by positivity) (M.level_one h.log)
  linarith only [h.transport, ht]

theorem CorrectionRegime.local_bound (h : CorrectionRegime M) : 32 * M.D * M.level ≤ 1 := by
  have hl := M.level_one h.log
  have hp := M.perturbationSize_pos
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith : 0 ≤ M.level)) h.transport

theorem BiasRates.correction_regime (h : BiasRates A l η) (hη : η ≤ 1) :
    ∀ᶠ t in l, CorrectionRegime (A.law t) := by
  have hd := h.toGrowth.target_zero.const_mul (2 * b.C + 1)
  have ht := (h.local_zero hη).const_mul (32 * ((2 * b.C + 1) + 2 * (3 * b.momentConstant)))
  have hs := (h.local_zero hη).const_mul (4 * exp 1 * (3 * b.momentConstant) * 32)
  rw [mul_zero] at hd ht hs
  filter_upwards [h.outcomes.eventually (eventually_ge_atTop 1),
    h.toGrowth.log_target.eventually (eventually_ge_atTop 1),
    hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    ht.eventually (gt_mem_nhds zero_lt_one),
    hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t h1 h2 h3 h4 h5
  refine ⟨h1,h2,h3.le,?_,?_⟩
  · refine le_trans (le_of_eq ?_) h4.le
    rw [Model.localSize_eq]
    unfold Model.D Model.perturbationSize
    ring
  · refine le_trans (le_of_eq ?_) h5.le
    rw [Model.localSize_eq]
    unfold Model.perturbationSize
    ring

end TMO
