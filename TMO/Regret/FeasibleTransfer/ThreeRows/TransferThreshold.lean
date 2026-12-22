/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.TransferRegime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Size of the normalized threshold in the fixed-bank bound

The upper bound is uniform over the fixed grid. The threshold is
computed for the original distinguished outcome, including in the
comparison for a different primary outcome.
-/

@[expose] public section
open ELU Filter Real
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s g : ℕ} {T : Type*} {A : ModelArray b T} {l : Filter T}

def Model.thresholdSize (M : Model b n d s) (δ : ℝ) : Prop :=
  (δ * √d + 1) ^ 2 ≤ (16 * b.C ^ 2 + 2) * log M.V⁻¹

theorem RegretRates.thresholdSize (h : RegretRates A l) (G : Grid g) :
    ∀ᶠ t in l, ∀ k, (A.law t).thresholdSize ((A.law t).thresholdAt G k) := by
  apply eventually_all.mpr
  intro k
  obtain ⟨hη,hη'⟩ := G.range k
  have he := h.endpointRates.reparametrization_endpoint hη
  filter_upwards [h.bankRegime, h.toGrowth.endpointScale_pos hη,
    he.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with t hb hp hh
  let M := A.law t
  have h0 := (M.thresholdAt_mem hb.dimension G k).1
  have hi : M.thresholdAt G k ≤ 2 * M.endpointScale (G.η k) := ((div_lt_iff₀ hp).mp hh).le
  have hl := zero_le_one.trans hb.log
  have hv := M.v₀_pos hb.outcomes
  have hd : (0 : ℝ) < A.d t := by exact_mod_cast hb.outcomes
  have h1 : (M.thresholdAt G k * √(A.d t)) ^ 2 ≤ 8 * b.C ^ 2 * log M.V⁻¹ := by
    rw [mul_pow, sq_sqrt hd.le]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hi 2) hd.le).trans ?_
    rw [Model.endpointScale, mul_pow, sq_sqrt (by positivity)]
    calc
      _ ≤ (2 : ℝ) ^ 2 * (2 * 1 * (b.C ^ 2 / A.d t) * log M.V⁻¹) * A.d t := by
        have hu := (M.v₀_bounds hb.outcomes).2
        gcongr
      _ = _ := by field_simp; ring
  change (M.thresholdAt G k * √(A.d t) + 1) ^ 2 ≤ (16 * b.C ^ 2 + 2) * log M.V⁻¹
  have h2 : 1 ≤ log M.V⁻¹ := hb.log
  linarith only [h1, h2, sq_nonneg (M.thresholdAt G k * √(A.d t) - 1)]

theorem RegretRates.sharedReady (h : RegretRates A l) (G : Grid g) :
    ∀ᶠ t in l, ∀ j k, TransferRegime ((A.law t).withPrimary j) ∧ 128 ≤ A.d t ∧
      ((A.law t).withPrimary j).thresholdSize ((A.law t).thresholdAt G k) := by
  filter_upwards [h.transferReady G, h.thresholdSize G,
    h.outcomes.eventually (eventually_ge_atTop 128)] with t ht hs hd j k
  exact ⟨(ht j k).1, hd, hs k⟩

end TMO
