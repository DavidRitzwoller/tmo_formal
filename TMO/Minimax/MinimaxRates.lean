/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.MinimaxRisk
public import ELU.Asymptotics.Rates.LogarithmicOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Dimensions and constants in Theorem 4.2

The limiting conditions involve only the three dimensions. Laws are
quantified after a sample size has been fixed. The convention of
Section 3 permits a common c and reciprocal upper bound for all
the two-sided comparisons and balance.
-/

@[expose] public section
open Real Filter Topology ELU
namespace TMO

variable {T : Type*} {n d s : T → ℕ} {l : Filter T}

/-- A common pair of comparison constants. -/
noncomputable def Bounds.common (c : ℝ) (hc : 0 < c) : Bounds :=
  ⟨c, c⁻¹, hc, inv_pos.mpr hc⟩

/-- Dimension limits in part (i) of Theorem 4.2. -/
structure MinimaxRates (n d s : T → ℕ) (l : Filter T) : Prop where
  units : Tendsto n l atTop
  outcomes : Tendsto d l atTop
  layers : Tendsto s l atTop
  sparse : Tendsto (fun i ↦ (s i : ℝ) * √(d i) / n i) l (𝓝 0)

/-- The two additional limits in `eq: constrained minimax endpoint conditions`. -/
structure MinimaxEndpointRates (n d s : T → ℕ) (l : Filter T) : Prop extends
    MinimaxRates n d s l where
  projection : Tendsto (fun i ↦ (d i : ℝ) * ((s i : ℝ) / n i) ^ 2 * log ((n i : ℝ) / s i))
    l (𝓝 0)
  moderate : Tendsto (fun i ↦ log (n i) / d i) l (𝓝 0)

/-- The sparsity level eventually satisfies the integer restrictions of
the model. There is no need to impose these on an initial segment. -/
theorem MinimaxRates.dimensions (h : MinimaxRates n d s l) :
    ∀ᶠ i in l, 2 ≤ s i ∧ s i < n i - 1 ∧ 1 ≤ d i ∧ 1 ≤ log (s i) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.layers)
  filter_upwards [h.units.eventually (eventually_ge_atTop 3),
    h.layers.eventually (eventually_ge_atTop 2), h.outcomes.eventually (eventually_ge_atTop 1),
    h.sparse.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hl.eventually (eventually_ge_atTop 1)] with i hn hs hd hr hl'
  refine ⟨hs,?_,hd,hl'⟩
  have hn' : 0 < (n i : ℝ) := by exact_mod_cast (show 0 < n i by omega)
  have hd' : 1 ≤ √(d i) := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  have ht : (2 : ℝ) * s i < n i := by
    linarith only [(div_lt_iff₀ hn').mp hr,
      le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (s i)) hd']
  have : 2 * s i < n i := by exact_mod_cast ht
  omega

/-- The two exceptional probabilities in the matching proof both vanish. -/
theorem MinimaxRates.exceptional (h : MinimaxRates n d s l) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ i in l, 16 * (logOrder C (s i) : ℝ) ^ 4 / s i ≤ 1 / 8 := by
  have hv := ((tendsto_logOrder_pow_div hC 4).comp h.layers).const_mul 16
  rw [mul_zero] at hv
  filter_upwards [hv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with i hi
  rw [mul_div_assoc]
  exact hi.le

end TMO
