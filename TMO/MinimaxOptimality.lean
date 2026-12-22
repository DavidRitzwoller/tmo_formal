/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import TMO.Minimax.UpperBound.MinimaxEnvelope
public import TMO.Minimax.LowerBound.MinimaxLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 4.2. Minimax optimality

Keep both logarithmic factors in part (ii). The subtraction is
inside the supremum over laws. All coefficients are fixed before
choosing any sequence of dimensions.
-/

@[expose] public section
open Filter Real
open scoped ENNReal
namespace TMO

variable {b : Bounds}

/-- The minimax value is finite even though individual procedures
may have infinite second moment. -/
theorem minimaxRisk_finite (b : Bounds) (n d s : ℕ) : minimaxRisk b n d s ≠ ∞ :=
  ne_of_lt ((minimaxRisk_le_one b n d s).trans_lt ENNReal.one_lt_top)

/-- The two parts with the same common class bounds. -/
theorem minimax_optimality_bounds (hl : b.c < 1) (hu : 1 < b.C) :
    (∃ k : ℝ, 0 < k ∧ ∀ {T : Type*} {n d s : T → ℕ} {l : Filter T},
      MinimaxRates n d s l → ∀ᶠ i in l,
        k * (1 / log (s i) ^ 2) * min (s i / √(d i)) 1 ≤
          (minimaxRisk b (n i) (d i) (s i)).toReal) ∧
    (∀ η : ℝ, 0 < η → η ≤ 1 → ∃ k C : ℝ, 0 < k ∧ 0 < C ∧
      ∀ {T : Type*} {n d s : T → ℕ} {l : Filter T},
        MinimaxEndpointRates n d s l → ∀ᶠ i in l,
          k * (1 / (√(log (n i)) * log (s i) ^ 2)) *
            sSup (Set.range fun M : Model b (n i) (d i) (s i) ↦
              |M.B (M.endpoint η)| / M.V - C * M.riskRate η) ≤
          (minimaxRisk b (n i) (d i) (s i)).toReal) := by
  constructor
  · obtain ⟨k,hk,h⟩ := minimax_lower hl hu
    refine ⟨k,hk,?_⟩
    intro T n d s l hr
    exact (h hr).mono fun i hi ↦ (ENNReal.ofReal_le_iff_le_toReal
      (minimaxRisk_finite _ _ _ _)).mp hi
  · intro η hη hη'
    obtain ⟨k,hk,h⟩ := minimax_lower hl hu
    have he := b.envelope_pos
    refine ⟨k / b.envelope, 1, by positivity, zero_lt_one, ?_⟩
    intro T n d s l hr
    filter_upwards [h hr.toMinimaxRates, hr.dimensions, hr.scale (b := b) hη hη',
        (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hr.units)).eventually
          (eventually_gt_atTop 0)] with i hi hdim hs hn
    have hn' : 0 < log (n i) := hn
    have hs' : 0 < log (s i) := zero_lt_one.trans_le hdim.2.2.2
    have hp := minimax_envelope hl.le hu.le (by have := hdim.1; omega : 1 ≤ s i) hdim.2.1 hs
    have hb := (ENNReal.ofReal_le_iff_le_toReal (minimaxRisk_finite _ _ _ _)).mp hi
    simp only [one_mul]
    refine le_trans (mul_le_mul_of_nonneg_left hp (by positivity)) (le_trans ?_ hb)
    exact le_of_eq (by field_simp)

/-- Theorem 4.2, `thm: constrained minimax lower bound`. Use any
common lower comparison constant c in (0,1) and reciprocal upper bound. -/
theorem minimax_optimality (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    let b := Bounds.common c hc
    (∃ k : ℝ, 0 < k ∧ ∀ {T : Type*} {n d s : T → ℕ} {l : Filter T},
      MinimaxRates n d s l → ∀ᶠ i in l,
        k * (1 / log (s i) ^ 2) * min (s i / √(d i)) 1 ≤
          (minimaxRisk b (n i) (d i) (s i)).toReal) ∧
    (∀ η : ℝ, 0 < η → η ≤ 1 → ∃ k C : ℝ, 0 < k ∧ 0 < C ∧
      ∀ {T : Type*} {n d s : T → ℕ} {l : Filter T},
        MinimaxEndpointRates n d s l → ∀ᶠ i in l,
          k * (1 / (√(log (n i)) * log (s i) ^ 2)) *
            sSup (Set.range fun M : Model b (n i) (d i) (s i) ↦
              |M.B (M.endpoint η)| / M.V - C * M.riskRate η) ≤
          (minimaxRisk b (n i) (d i) (s i)).toReal) :=
  minimax_optimality_bounds (b := Bounds.common c hc) hc' ((one_lt_inv₀ hc).mpr hc')

end TMO
