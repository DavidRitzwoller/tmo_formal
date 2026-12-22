/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.GramPairSymbol
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Determinant scale for a pair of normalized Gram entries
-/

@[expose] public section
open Matrix Real Finset
open ELU
namespace TMO
variable {d : ℕ} {w : Fin d → ℝ} {c C F : ℝ}

theorem gramPair_scale (hd : 0 < d) (hf : 0 ≤ F) :
    PencilScale (Fin 4) (F / √d) (1 + 16 * F)
      (768 * (1 + 16 * F) ^ 4 * (F / √d)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hu : F / √d ≤ F := div_le_self hf (one_le_sqrt.mpr hd')
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  · norm_num [detFactor, Fintype.card_perm, Nat.factorial]
    linarith
  · rw [Fintype.card_fin, Nat.cast_ofNat]
    have ht : 1 ≤ (1 + 16 * F) ^ 4 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    have hp : 0 ≤ F / √d := by positivity
    linarith [mul_le_mul_of_nonneg_right ht hp]

theorem gramPairSymbol_scale (hd : 0 < d) (hC : 0 < C) (hw : ∀ j, |w j| ≤ C) (u v : ℝ) :
    let F := gramFrequency C u v
    ArrayScale (gramPairSymbol w u v) (F / √d) (1 + 16 * F)
      (768 * (1 + 16 * F) ^ 4 * (F / √d)) :=
  ⟨gramPair_scale hd (by unfold gramFrequency; positivity), fun _ ↦ gramPairMatrix_hermitian _ _,
    gramPairSymbol_bound hd hC hw u v⟩

/-- After taking two derivatives the dimension occurs only once. -/
theorem gramPair_scale_sq (hd : 0 < d) (F : ℝ) :
    ((d : ℝ) * (768 * (1 + 16 * F) ^ 4 * (F / √d))) ^ 2 =
      d * (768 ^ 2 * (1 + 16 * F) ^ 8 * F ^ 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [mul_pow, mul_pow, div_pow, sq_sqrt hd'.le]
  field_simp

/-- The denominator in frequency space dominates constants and
the sum of squared frequencies. -/
noncomputable def gramFrequencyScale (c : ℝ) := 2 + 128 / c ^ 2

theorem gramFrequencyScale_pos (c : ℝ) : 0 < gramFrequencyScale c := by
  unfold gramFrequencyScale
  positivity

theorem gramFrequencyScale_lower (hc : 0 < c) (u v : ℝ) :
    2 + (u ^ 2 + v ^ 2) ≤ gramFrequencyScale c * gramDenominator c u v := by
  rw [gramFrequencyScale, add_mul, gramDenominator, mul_add (128 / c ^ 2), mul_one,
    show 128 / c ^ 2 * (c ^ 2 * (u ^ 2 + v ^ 2) / 128) = u ^ 2 + v ^ 2 by field_simp]
  linarith [show 0 ≤ 128 / c ^ 2 by positivity, show 0 ≤ c ^ 2 * (u ^ 2 + v ^ 2) by positivity]

theorem gramFrequency_le (hc : 0 < c) (hC : 0 < C) (u v : ℝ) :
    gramFrequency C u v ≤ C * gramFrequencyScale c * gramDenominator c u v := by
  rw [gramFrequency, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (gramFrequencyScale_lower hc u v)) hC.le
  have he (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]
  linarith [he u, he v]

end TMO
