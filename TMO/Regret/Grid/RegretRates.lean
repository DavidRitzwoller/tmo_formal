/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.Grid.RegretGrid
public import TMO.Model.BiasRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consequences of the regret rate

The controls in the first display here are simultaneous. They do not
require the oracle index to stabilize as the model varies.
-/

@[expose] public section
open Filter Real
open scoped Topology
namespace TMO
variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)
  {T : Type*} {A : ModelArray b T} {l : Filter T} {η : ℝ}

theorem Model.regret_controls (hl : 1 ≤ log M.V⁻¹) :
    0 ≤ M.regretRate ∧
    (d : ℝ) * M.V * log M.V⁻¹ ^ 3 ≤ M.regretRate ^ 2 ∧
    log M.V⁻¹ / √d ≤ M.regretRate ∧
    (s : ℝ) * √d / n ≤ M.regretRate ^ 2 := by
  have hl' := zero_lt_one.trans_le hl
  have hv := M.target_pos
  unfold regretRate
  have hp : 0 ≤ √(d * M.V) * log M.V⁻¹ ^ ((3 : ℝ) / 2) := by positivity
  have hq : 0 ≤ log M.V⁻¹ / √d := by positivity
  have hs := sqrt_nonneg (s * √d / n)
  refine ⟨by positivity, ?_, by linarith only [hp, hs], ?_⟩
  · have he : (√(d * M.V) * log M.V⁻¹ ^ ((3 : ℝ) / 2)) ^ 2 =
        (d : ℝ) * M.V * log M.V⁻¹ ^ 3 := by
      rw [mul_pow, sq_sqrt (by positivity), ← rpow_mul_natCast hl'.le]
      norm_num
    rw [← he]
    exact pow_le_pow_left₀ hp (by linarith only [hq, hs]) 2
  · exact (sq_sqrt (by positivity : 0 ≤ (s : ℝ) * √d / n)).symm.le.trans
      (pow_le_pow_left₀ hs (by linarith only [hp, hq]) 2)

/-- Dominate all bias rates on the grid without losing a factor of log. -/
theorem Model.regret_controls_bias (hl : 1 ≤ log M.V⁻¹) (hv : M.V ≤ 1) (hη : 0 ≤ η) :
    (d : ℝ) * M.V ^ (1 + η) * log M.V⁻¹ ≤ M.regretRate ^ 2 := by
  have he := rpow_le_rpow_of_exponent_ge M.target_pos hv (show (1 : ℝ) ≤ 1 + η by linarith)
  rw [rpow_one] at he
  have h3 : log M.V⁻¹ ≤ log M.V⁻¹ ^ 3 := le_self_pow₀ hl (by decide)
  have := M.target_pos
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) h3
    (by linarith) (by positivity)).trans (M.regret_controls hl).2.1

theorem Model.biasRate_le_regret (hl : 1 ≤ log M.V⁻¹) (hv : M.V ≤ 1)
    (hr : M.regretRate ≤ 1) (hη : 0 ≤ η) : M.biasRate η ≤ 3 * M.regretRate := by
  obtain ⟨h, -, hq, hs⟩ := M.regret_controls hl
  have h2 := pow_le_of_le_one h hr (by decide : (2 : ℕ) ≠ 0)
  have ht := (div_le_div_of_nonneg_right hl (sqrt_nonneg d)).trans hq
  unfold biasRate
  linarith only [M.regret_controls_bias hl hv hη, ht, hs, h2]

theorem RegretRates.controls (h : RegretRates A l) :
    ∀ᶠ t in l, 1 ≤ log (A.law t).V⁻¹ ∧ (A.law t).V ≤ 1 ∧
      0 ≤ (A.law t).regretRate ∧ (A.law t).regretRate ≤ 1 := by
  filter_upwards [h.toGrowth.log_target.eventually (eventually_ge_atTop 1),
    h.toGrowth.target_zero.eventually (gt_mem_nhds zero_lt_one),
    h.rate.eventually (gt_mem_nhds zero_lt_one)] with t hl hv hr
  exact ⟨hl, hv.le, ((A.law t).regret_controls hl).1, hr.le⟩

theorem RegretRates.biasRates (h : RegretRates A l) (hη : 0 ≤ η) : BiasRates A l η := by
  refine ⟨h.toGrowth, squeeze_zero' ?_ ?_ (show Tendsto
    (fun t ↦ (A.law t).regretRate ^ 2 + (A.law t).regretRate ^ 2) l (𝓝 0) by
    simpa using (h.rate.pow 2).add (h.rate.pow 2))⟩
  · filter_upwards [h.controls] with t ht
    have := (A.law t).target_pos
    have := zero_lt_one.trans_le ht.1
    positivity
  · filter_upwards [h.controls] with t ht
    exact add_le_add ((A.law t).regret_controls_bias ht.1 ht.2.1 hη)
      ((A.law t).regret_controls ht.1).2.2.2

theorem RegretRates.dimension_target (h : RegretRates A l) :
    Tendsto (fun t ↦ (A.d t : ℝ) * (A.law t).V) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun t ↦
    mul_nonneg (by positivity) (A.law t).target_pos.le) ?_ (show Tendsto
    (fun t ↦ (A.law t).regretRate ^ 2) l (𝓝 0) by simpa using h.rate.pow 2)
  filter_upwards [h.controls] with t ht
  exact (le_mul_of_one_le_right (mul_nonneg (by positivity) (A.law t).target_pos.le)
    (one_le_pow₀ ht.1)).trans ((A.law t).regret_controls ht.1).2.1

end TMO
