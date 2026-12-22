/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.Selector.ResidualNonzero
public import TMO.Regret.Selector.Selector
public import TMO.Regret.Grid.RegretRates
public import TMO.Variance.ConditionalVariance.NullPairs.FourLinearRate
public import ELU.Asymptotics.StochasticOrder.EventBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalization by the sample correlations

For `lem: fixed bank sample correlation normalization` the independent
regression innovation gives almost sure positivity. For the uniform
bound we use the exact second moments of the centered quadratic
products. The resulting union bound tends to zero since dV tends to zero.
-/

@[expose] public section
open ELU MeasureTheory Filter Finset
open scoped Topology
namespace TMO
variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)
  {T : Type*} {A : ModelArray b T} {l : Filter T}

/-- Display `eq: fixed bank strict sample correlation`, simultaneously. -/
theorem Model.penaltyWeight_pos :
    ∀ᵐ Y ∂M.P, ∀ j, 0 < penaltyWeight Y j ∧ penaltyWeight Y j ≤ 1 := by
  have hn : 0 < n := by have := M.three_le; omega
  filter_upwards [M.ae_goodPrimary, ae_all_iff.mpr M.residual_positive] with Y hy h j
  exact ⟨(one_sub_sampleCorrelation_sq hn (Y 0) (Y j.succ) hy.2.1 (h j)).2,
    sub_le_self _ (sq_nonneg _)⟩

theorem Model.sampleCov_error (hv : M.V ≤ b.c / 64 / 2) (j k : Fin (d + 1)) :
    M.P.real {Y | b.c / 64 < |sampleCov (Y j) (Y k) - M.outcomes.mat j k|} ≤
      8 * (b.C ^ 3 * M.V) / (b.c / 64) ^ 2 := by
  have hc := b.lower
  refine M.centered_array.sampleCov_tail j k M.n_pos (M.outcomes.diagonal j)
    (M.outcomes.diagonal k) (M.outcomes.abs_le _ _) (M.outcomes.abs_le _ _)
    (by positivity) ?_ M.centered_square_sum
  rw [M.centered_trace, mul_div_cancel_left₀ _ M.n_pos.ne', sub_right_comm,
    sub_self, zero_sub, abs_neg, abs_of_pos M.target_pos]
  exact hv

theorem Model.penaltyWeight_failure (hv : M.V ≤ b.c / 64 / 2) (j : Fin d) :
    M.P.real {Y | ¬ (b.c / 2 ≤ penaltyWeight Y j ∧ penaltyWeight Y j ≤ 1)} ≤
      24 * b.C ^ 3 / (b.c / 64) ^ 2 * M.V := by
  have h0 := M.sampleCov_error hv 0 0
  have h1 := M.sampleCov_error hv j.succ j.succ
  have h2 := M.sampleCov_error hv 0 j.succ
  rw [M.outcomes.diagonal] at h0 h1
  have hu := (measureReal_union_le _ _).trans (add_le_add h1 h2)
  refine le_trans (measureReal_mono ?_) (((measureReal_union_le _ _).trans
    (add_le_add h0 hu)).trans_eq (by ring))
  intro Y hY
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_contra! hh
  exact hY (sampleCorrelation_separation _ _ b.lower
    (M.outcomes.abs_le_off (Fin.succ_ne_zero j).symm) hh.1 hh.2.1 hh.2.2)

/-- All weights are bounded below on one high probability event,
including when the number of auxiliary outcomes varies. -/
theorem RegretRates.separation (h : RegretRates A l) {ε : ℝ} (he : 0 < ε) :
    EventBound (fun t ↦ (A.law t).P) l ε fun _ Y ↦
      ∀ j, b.c / 2 ≤ penaltyWeight Y j ∧ penaltyWeight Y j ≤ 1 := by
  have hc := b.lower
  let K := 24 * b.C ^ 3 / (b.c / 64) ^ 2
  have ht : Tendsto (fun t ↦ K * ((A.d t : ℝ) * (A.law t).V)) l (𝓝 0) := by
    simpa using h.dimension_target.const_mul K
  unfold EventBound
  filter_upwards [h.toGrowth.target_zero.eventually (gt_mem_nhds
    (by positivity : 0 < b.c / 64 / 2)), ht.eventually (gt_mem_nhds he)] with t hv hu
  have hh := sum_le_sum (s := univ) fun j _ ↦ (A.law t).penaltyWeight_failure hv.le j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm] at hh
  refine le_trans (measureReal_mono ?_) ((measureReal_iUnion_fintype_le _).trans
    (hh.trans hu.le))
  exact fun _ hY ↦ Set.mem_iUnion.mpr (not_forall.mp hY)

end TMO
