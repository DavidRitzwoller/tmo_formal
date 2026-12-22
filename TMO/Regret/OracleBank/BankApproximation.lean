/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.SelectionComparison.AnchorEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choice of block size for the bank approximation
-/

@[expose] public section
open ELU MeasureTheory Filter Real
namespace TMO
variable {b : Bounds} {g : ℕ} {T : Type*} {A : ModelArray b T} {l : Filter T}

/-- First fix the desired coefficient of the null probability. The block
size and crossing tolerance then stay fixed along the whole array. -/
theorem Bounds.bank_parameters (b : Bounds) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (α : ℝ), 0 < m ∧ 0 < α ∧ α ≤ 1 / 4 ∧
      768 * b.C ^ 2 * α + 864 * b.C ^ 4 / m ≤ ε := by
  have hc := b.upper
  obtain ⟨m,hm⟩ := exists_nat_gt (1728 * b.C ^ 4 / ε)
  have hp : (0 : ℝ) < m := lt_trans (by positivity) hm
  let α := min (ε / (1536 * b.C ^ 2)) (1 / 4)
  refine ⟨m,α,by exact_mod_cast hp, by unfold α; positivity, min_le_right _ _,?_⟩
  have ha : α * (1536 * b.C ^ 2) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have h1 := (div_lt_iff₀ hε).mp hm
  have h2 : 864 * b.C ^ 4 / m ≤ ε / 2 := (div_le_iff₀ hp).mpr (by linarith)
  linarith only [h2,ha]

/-- Expected squared anchor approximation on the entire fixed grid. -/
theorem RegretRates.anchor_approximation (h : RegretRates A l) (G : Grid g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in l, ∀ k, let M := A.law t
      let δ := M.thresholdAt G k
      (∫ Y, M.anchorEnergy δ Y ∂M.P) ≤
        M.V ^ 2 * (ε * M.H δ 1 0 + K * M.regretRate ^ 2) := by
  obtain ⟨m,α,hm,ha,ha',ht⟩ := b.bank_parameters hε
  refine ⟨_,b.bankRemainder_nonneg m ha,?_⟩
  filter_upwards [h.bankRegime,h.threshold_small G,
    h.outcomes.eventually (eventually_ge_atTop m)] with t hb hd hm'
  intro k
  exact (hb.anchor_energy (hd k) hm hm' ha ha').trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right ht ((A.law t).H_range _ _ _).1) le_rfl) (sq_nonneg _))

end TMO
