/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.BlockMarginalBound
public import TMO.Shared.PairSums.EqualPairBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equal and reversed off-diagonal pairs
-/

@[expose] public section
open MeasureTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η δ : ℝ} (M : Model b n d s)

theorem Model.clippedTerm_bound (h : VarianceRegime M) (δ : ℝ) (i j k l : Fin n) :
    |M.clippedTerm δ i j k l| ≤ (4 * b.C ^ 2) ^ 2 := by
  refine abs_integral_le_integral_abs.trans (le_trans ?_
    ((integral_abs_le_lpNorm_two (M.primaryFourth_moments i j k l 2 (by simp))).trans
      (M.primaryFourth_norm i j k l)))
  refine integral_mono (M.integrable_clippedChange h δ i j k l).abs
    (M.primaryFourth_moments i j k l).integrable.abs fun Y ↦ ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (M.abs_Ψ_sub _ _ _ _ _ _ _)

theorem Model.block_weighted_exp_zero (h : VarianceRegime M) (i j k l : Fin n) :
    Integrable (fun Y ↦ |primaryFourth i j k l Y| *
      exp (32 * M.level * M.blockDelta i j k l Y)) M.P ∧
    (∫ Y, |primaryFourth i j k l Y| * exp (32 * M.level * M.blockDelta i j k l Y) ∂M.P) ≤
      32 * (4 * b.C ^ 2) ^ 2 := by
  have hl : 0 ≤ M.level := zero_le_one.trans (M.level_one h.log)
  have hs := h.series
  unfold perturbationSize at hs
  have ht : 2 ^ 0 * exp 1 * (b.momentConstant * M.V) * (32 * M.level) ≤ 1 / 2 := by
    norm_num
    linarith only [hs]
  have hu := M.weighted_block_exp i j k l 0 (by positivity) ht
  norm_num at hu
  exact ⟨hu.1, hu.2.trans_eq (by ring)⟩

noncomputable def Bounds.nullBlockConstant (b : Bounds) : ℝ :=
  192 * exp 1 ^ 2 * (4 * b.C ^ 2) ^ 2

theorem Bounds.nullBlockConstant_nonneg (b : Bounds) : 0 ≤ b.nullBlockConstant := by
  unfold nullBlockConstant
  positivity

/-- No restrictions on the other pair are needed. -/
theorem Model.null_clippedTerm (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) (i j k l : Fin n) (hn : M.units.mat i j = 0) :
    |M.clippedTerm δ i j k l| ≤ b.nullBlockConstant * M.V ^ η := by
  obtain ⟨hi,hb⟩ := M.block_weighted_exp_zero h i j k l
  have := M.target_pos
  refine abs_integral_le_integral_abs.trans ?_
  refine le_trans (integral_mono (M.integrable_clippedChange h δ i j k l).abs
    (hi.const_mul (6 * exp 1 ^ 2 * M.V ^ η)) ?_) ?_
  · intro Y
    dsimp only
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (M.null_clippedChange h h1 hδ i j k l hn Y)
      (abs_nonneg _)).trans_eq (by ring)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by
      unfold Bounds.nullBlockConstant
      ring)

/-- Display `eq: repeated index equal pair bound`. -/
theorem Model.equal_pair_bound (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    |quadPart sameOffPair (M.clippedTerm δ)| ≤
      2 * (M.V / b.c) ^ 2 * ((4 * b.C ^ 2) ^ 2 * (s * √d / n) +
        b.nullBlockConstant * M.V ^ η) := by
  have hp := M.target_pos
  have hn := M.n_pos
  have hc := b.lower
  have hB := b.nullBlockConstant_nonneg
  have ht := quadPart_sameOffPair_bound (fun i j ↦ M.units.mat i j) (M.clippedTerm δ)
    M.sparse (sq_nonneg (4 * b.C ^ 2)) (by positivity : 0 ≤ b.nullBlockConstant * M.V ^ η)
    (M.clippedTerm_right δ) (fun i j _ ↦ M.clippedTerm_bound h δ i j i j)
    (fun i j _ ↦ M.null_clippedTerm h h1 hδ i j i j)
  rw [Fintype.card_fin] at ht
  have hi : 1 / (n : ℝ) ≤ M.V / b.c := by
    rw [le_div_iff₀ hc, one_div, inv_mul_eq_div]
    exact M.target_bounds.1
  have hd : 1 ≤ √d := Real.one_le_sqrt.mpr (by exact_mod_cast h.outcomes)
  refine ht.trans ?_
  calc
    _ = 2 * (1 / (n : ℝ)) ^ 2 * ((4 * b.C ^ 2) ^ 2 * ((s : ℝ) / n) +
        b.nullBlockConstant * M.V ^ η) := by field_simp
    _ ≤ _ := by
      have hs := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) s) hd
      gcongr

end TMO
