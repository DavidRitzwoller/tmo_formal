/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.OracleBank.BankRegime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Standardized population screen levels at the grid cutoffs
-/

@[expose] public section
open ELU Filter Real
open scoped Topology
namespace TMO
variable {b : Bounds} {g : ℕ} {T : Type*} {A : ModelArray b T} {l : Filter T}

/-- Lemma 4.1(ii) is in terms of the full auxiliary block. The weighted
product calculation uses the eigenvalues after population regression. -/
theorem RegretRates.bank_level (h : RegretRates A l) (G : Grid g) (k : Fin g) (κ : ℝ) :
    Tendsto (fun t ↦ κ * (A.law t).thresholdAt G k /
      (gramScale (A.law t).θ 1 0 * √(log (A.law t).V⁻¹))) l (𝓝 (κ * √(2 * G.η k))) := by
  have hη := (G.range k).1
  have he := h.endpointRates.reparametrization_endpoint hη
  have ht := (he.mul_const (κ * √(2 * G.η k))).div h.toGrowth.auxRatio_one one_ne_zero
  rw [one_mul, div_one] at ht
  refine ht.congr' ?_
  filter_upwards [h.bankRegime,h.toGrowth.endpointScale_pos hη] with t hb hs
  let M := A.law t
  have hv := M.v₀_pos hb.outcomes
  have hp := M.θ_sq_pos hb.outcomes
  have hl : 0 < log M.V⁻¹ := zero_lt_one.trans_le hb.log
  have hd : 0 < (A.d t : ℝ) := by exact_mod_cast hb.outcomes
  change M.endpoint (G.η k) / M.endpointScale (G.η k) * (κ * √(2 * G.η k)) / M.auxRatio =
    κ * M.endpoint (G.η k) / (gramScale M.θ 1 0 * √(log M.V⁻¹))
  rw [← M.endpointScale_ratio hb.outcomes hl hη κ]
  simp only [Model.auxRatio, gramScale, show (0 : ℝ) ^ 2 = 0 by norm_num,
    add_zero, sqrt_one, one_mul]
  change 0 < M.endpointScale (G.η k) at hs
  field_simp

end TMO
