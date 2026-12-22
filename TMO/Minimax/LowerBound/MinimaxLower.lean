/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.MinimaxRates
public import TMO.Minimax.LowerBound.MatchingLower
public import TMO.Minimax.LowerBound.MatchingConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 4.2(i). Minimax lower bound

Use `eq: moment matching order` and `eq: positive weighted matching covariance`.
The comparison constant is fixed before choosing a dimension sequence.
-/

@[expose] public section
open Filter Real Topology ELU
namespace TMO

variable {b : Bounds}

/-- A sufficiently small positive amplitude fits the given uniform
conditioning and balance bounds. -/
theorem Bounds.matching_constant (hl : b.c < 1) (hu : 1 < b.C) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 32 ∧ b.c ≤ 1 - a ∧ 1 + a ≤ b.C := by
  let a := min (1 / 32) (min (1 - b.c) (b.C - 1))
  have ha : 0 < a := lt_min (by norm_num) (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu))
  have hj : a ≤ min (1 - b.c) (b.C - 1) := min_le_right _ _
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hj
  exact ⟨a, ha, min_le_left _ _, by linarith, by linarith⟩

/-- Part (i) with any pair of common comparison constants straddling one. -/
theorem minimax_lower (hl : b.c < 1) (hu : 1 < b.C) :
    ∃ k : ℝ, 0 < k ∧ ∀ {T : Type*} {n d s : T → ℕ} {l : Filter T},
      MinimaxRates n d s l → ∀ᶠ i in l,
        ENNReal.ofReal (k * (1 / log (s i) ^ 2) * min (s i / √(d i)) 1) ≤
          minimaxRisk b (n i) (d i) (s i) := by
  obtain ⟨a,ha,ha',hal,hau⟩ := Bounds.matching_constant hl hu
  let C := 4 / log 2
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hC : 2 / log 2 < C := by unfold C; gcongr; norm_num
  have hp : 0 < C := by unfold C; positivity
  refine ⟨a / (64 * (2 * C + 1) ^ 2), by positivity, ?_⟩
  intro T n d s l h
  have hdist := matchingDistance_eventually ha (by linarith) hC h.units h.layers
    h.outcomes h.sparse
  filter_upwards [h.dimensions, h.exceptional hp, hdist] with i hi he ht
  obtain ⟨hs,hs',hd,hlog⟩ := hi
  have hL := logOrder_pos hp (s i)
  have hlow := matching_lower (by omega : 1 ≤ s i) hs' hd hL ha ha' hal hau ht he
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlow
  have hpos : 0 < log (s i) := by linarith
  calc
    _ = a * min (s i / √(d i)) 1 / (64 * ((2 * C + 1) * log (s i)) ^ 2) := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by gcongr; exact logOrder_le hp hs hlog)

end TMO
