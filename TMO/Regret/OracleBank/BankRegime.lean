/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.Grid.RegretRates
public import TMO.Reparametrization
public import TMO.Bias.Residualization.CorrectionRegime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eventual bounds in the fixed-bank argument
-/

@[expose] public section
open Filter Real
open scoped Topology
namespace TMO
variable {b : Bounds} {n d s g : ℕ} {T : Type*} {A : ModelArray b T} {l : Filter T}

/-- All finite inequalities used for the screening comparison below are
consequences of the regret rate. -/
structure BankRegime (M : Model b n d s) : Prop extends CorrectionRegime M where
  dimension : 2 ≤ d
  target : M.V ≤ 1
  rate : M.regretRate ≤ 1
  rowTail : exp (-(((d : ℝ) + 1) / (16 * b.C))) ≤ M.V

theorem RegretRates.endpointRates (h : RegretRates A l) : EndpointRates A l := by
  have hb := h.biasRates (η := 1) zero_le_one
  refine ⟨h.toGrowth, hb.sparse, hb.projection le_rfl, squeeze_zero' ?_ ?_ h.rate⟩
  · filter_upwards [h.controls] with t ht
    exact div_nonneg (zero_le_one.trans ht.1) (by positivity)
  filter_upwards [h.controls, h.outcomes.eventually (eventually_ge_atTop 1)] with t ht hd
  have hd' : (1 : ℝ) ≤ A.d t := by exact_mod_cast hd
  exact (div_le_div_of_nonneg_left (zero_le_one.trans ht.1)
    (sqrt_pos.mpr (zero_lt_one.trans_le hd')) (sqrt_le_self_iff.mpr (.inr hd'))).trans
    ((A.law t).regret_controls ht.1).2.2.1

theorem RegretRates.bankRegime (h : RegretRates A l) :
    ∀ᶠ t in l, BankRegime (A.law t) := by
  have hp := b.upper
  have hm := h.endpointRates.moderate.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (16 * b.C) by positivity))
  filter_upwards [h.controls, h.outcomes.eventually (eventually_ge_atTop 2),
    (h.biasRates (η := 1) zero_le_one).correction_regime le_rfl, hm] with t ht hd hc hm'
  refine ⟨hc,hd,ht.2.1,ht.2.2.2,?_⟩
  have he := (div_lt_div_iff₀ (by exact_mod_cast (show 0 < A.d t by omega) :
    (0 : ℝ) < A.d t) (by positivity : 0 < 16 * b.C)).mp hm'
  rw [← (A.law t).inverse_log_exp, exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  linarith only [he]

theorem RegretRates.threshold_small_of_pos (h : RegretRates A l) (G : Grid g)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t in l, ∀ k, (A.law t).thresholdAt G k ∈ Set.Icc (0 : ℝ) a := by
  apply eventually_all.mpr
  intro k
  obtain ⟨hη,hη'⟩ := G.range k
  have he := h.endpointRates.reparametrization_endpoint hη
  have hm := h.endpointRates.moderate.const_mul (8 * b.C ^ 2)
  rw [mul_zero] at hm
  filter_upwards [h.bankRegime, h.toGrowth.endpointScale_pos hη,
    he.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    hm.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < a ^ 2))]
    with t hb hp hh hm'
  let M := A.law t
  have h0 := (M.thresholdAt_mem hb.dimension G k).1
  refine ⟨h0, le_of_sq_le_sq ?_ ha.le⟩
  have hi : M.thresholdAt G k ≤ 2 * M.endpointScale (G.η k) := ((div_lt_iff₀ hp).mp hh).le
  have hl := zero_le_one.trans hb.log
  have hv := M.v₀_pos hb.outcomes
  refine (pow_le_pow_left₀ h0 hi 2).trans (le_trans ?_ hm'.le)
  rw [Model.endpointScale, mul_pow, sq_sqrt (by positivity)]
  calc
    _ ≤ (2 : ℝ) ^ 2 * (2 * 1 * (b.C ^ 2 / A.d t) * log M.V⁻¹) := by
      have hu := (M.v₀_bounds hb.outcomes).2
      gcongr
    _ = _ := by change _ = 8 * b.C ^ 2 * (log M.V⁻¹ / A.d t); ring

theorem RegretRates.threshold_small (h : RegretRates A l) (G : Grid g) :
    ∀ᶠ t in l, ∀ k, (A.law t).thresholdAt G k ∈ Set.Icc (0 : ℝ) (1 / 4) :=
  h.threshold_small_of_pos G (by norm_num)

end TMO
