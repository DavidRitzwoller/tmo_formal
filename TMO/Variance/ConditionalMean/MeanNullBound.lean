/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalMean.MeanNullComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The conditional mean remainder summed over the null pairs
-/

@[expose] public section
open MeasureTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η δ : ℝ} (M : Model b n d s)

noncomputable def Bounds.meanExterior (b : Bounds) : ℝ :=
  1 / (1 / 8) ^ 4 * (4 * b.C ^ 2 * (24 * b.momentConstant) ^ 4) +
  544 / (1 / 8) ^ 4 * (4 * b.C ^ 2 * (30 * b.momentConstant) ^ 5)

theorem Bounds.meanExterior_nonneg (b : Bounds) : 0 ≤ b.meanExterior := by
  have := b.momentConstant_pos
  unfold meanExterior
  positivity

noncomputable def Bounds.meanNullConstant (b : Bounds) : ℝ :=
  16512 * exp 1 * (3 * exp 1) * b.squareExp + b.meanExterior

theorem Bounds.meanNullConstant_nonneg (b : Bounds) : 0 ≤ b.meanNullConstant := by
  have := b.meanExterior_nonneg
  have := b.squareExp_nonneg
  unfold meanNullConstant
  positivity

/-- `eq: conditional mean raw null complement fixed moments` and the
first inequality of `eq: conditional mean raw null complement l2`. -/
theorem Model.mean_exterior_norm (h : VarianceRegime M) (i j : Fin n) :
    1 / (1 / 8) ^ 4 * lpNorm (fun Y ↦ primaryProduct i j Y * M.R i j Y ^ 4) 2 M.P +
      544 * √d / (1 / 8) ^ 4 * lpNorm (fun Y ↦ primaryProduct i j Y * M.R i j Y ^ 5) 2 M.P ≤
      b.meanExterior * M.V ^ 4 := by
  have hv := M.target_pos
  have hm := b.momentConstant_pos
  have he := add_le_add
    (mul_le_mul_of_nonneg_left (M.product_R_norm i j (by decide : 0 < 4))
      (by norm_num : (0 : ℝ) ≤ 1 / (1 / 8) ^ 4))
    (mul_le_mul_of_nonneg_left (M.product_R_norm i j (by decide : 0 < 5))
      (by positivity : (0 : ℝ) ≤ 544 * √d / (1 / 8) ^ 4))
  unfold Bounds.meanExterior
  rw [add_mul]
  refine he.trans (add_le_add (le_of_eq ?_) ?_)
  · push_cast
    ring
  · refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right (by positivity) h.smallProduct)
    push_cast
    ring

theorem Model.mean_exterior_order (h : VarianceRegime M) (h1 : η ≤ 1) :
    M.V ^ 4 ≤ M.V ^ (2 + η) * M.level ^ 2 := by
  have hv := M.target_pos
  have hl := M.level_one h.log
  have he : M.V ^ 4 ≤ M.V ^ (2 + η) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hv h.smallTarget (by push_cast; linarith)
  exact he.trans (le_mul_of_one_le_right (by positivity) (by nlinarith))

/-- `eq: conditional mean null pair root mean square bound`. -/
theorem Model.mean_null_pair_norm (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) (i j : Fin n) (hn : M.units.mat i j = 0) :
    lpNorm (fun Y ↦ primaryProduct i j Y * M.rawRemainder i j δ Y) 2 M.P ≤
      b.meanNullConstant * (M.V ^ (2 + η) * M.level ^ 2) := by
  obtain ⟨hi,he⟩ := M.raw_envelope_norm h i j
  have hv := M.target_pos
  have ha : 0 ≤ 16512 * exp 1 * (3 * M.V ^ η * exp 1) * M.level ^ 2 := by positivity
  have ht := lpNorm_weighted_local (M.allMoments_primaryProduct i j) (M.allMoments_R i j)
    hi (M.rawEnvelope_nonneg i j) zero_le_one (by positivity : 0 ≤ 544 * √d)
    (by norm_num : (0 : ℝ) < 1 / 8) ha (M.R_nonneg i j)
    (M.raw_remainder_local h h1 hδ i j hn) (M.raw_remainder_outside h i j δ)
  unfold Bounds.meanNullConstant
  rw [add_mul]
  refine ht.trans (add_le_add ((mul_le_mul_of_nonneg_left he ha).trans_eq ?_)
    ((M.mean_exterior_norm h i j).trans (mul_le_mul_of_nonneg_left
      (M.mean_exterior_order h h1) b.meanExterior_nonneg)))
  rw [Real.rpow_add hv, Real.rpow_two]
  ring

/-- Part (iii) of `lem: conditional mean residualization aggregates`. -/
theorem Model.mean_remainder_norm (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    lpNorm (pairAverage (M.meanRemainder δ)) 2 M.P ≤
      2 * b.meanNullConstant * (M.V ^ (2 + η) * (d * log M.V⁻¹ + log M.V⁻¹ ^ 2)) := by
  have hv := M.target_pos
  have hc := b.meanNullConstant_nonneg
  have he (i j : Fin n) :
      lpNorm (M.meanRemainder δ i j) 2 M.P ≤
        b.meanNullConstant * (M.V ^ (2 + η) * M.level ^ 2) := by
    unfold meanRemainder
    split
    · exact M.mean_null_pair_norm h h1 hδ i j (by assumption)
    · rw [lpNorm_zero]
      positivity
  refine (lpNorm_pairAverage_uniform (M.memLp_meanRemainder δ) one_le_two
    (by positivity : 0 ≤ b.meanNullConstant * (M.V ^ (2 + η) * M.level ^ 2)) he).trans ?_
  have ht : M.level ^ 2 ≤ 2 * (d * log M.V⁻¹ + log M.V⁻¹ ^ 2) :=
    (quadraticLevel_sq d (zero_le_one.trans h.log)).2
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ M.V ^ (2 + η))) hc).trans_eq (by ring)

end TMO
