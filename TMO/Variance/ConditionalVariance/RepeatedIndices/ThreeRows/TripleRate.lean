/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.TripleAggregate
public import TMO.Variance.ConditionalVariance.ConditionalVarianceRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The three-row rate after division by the fourth power of n
-/

@[expose] public section
open ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {η δ : ℝ}

noncomputable def tripleCutoff : ℝ := 748 * 12 ^ 2 * 2 * (3 * exp 1 ^ 2) * 10

theorem tripleCutoff_pos : 0 < tripleCutoff := by unfold tripleCutoff; positivity

theorem Model.tripleFactor_rate (h : VarianceRegime M) (η : ℝ) :
    M.tripleFactor η * M.V ≤ tripleCutoff * M.conditionalRate η := by
  have ht := M.conditional_level h η 3
  rw [Nat.cast_ofNat] at ht
  have hh := mul_le_mul_of_nonneg_left ht
    (show (0 : ℝ) ≤ 748 * 12 ^ 2 * 2 * (3 * exp 1 ^ 2) by positivity)
  unfold tripleFactor tripleCutoff
  linarith only [hh]

noncomputable def Bounds.tripleSupport (b : Bounds) : ℝ :=
  24 * (b.clippedComparisonConstant + b.tripleLinearConstant) / b.c

noncomputable def Bounds.tripleNull (b : Bounds) : ℝ :=
  4 * tripleCutoff * b.blockSumConstant * ((2 * b.C + 1) ^ 2 + 1) / b.c

theorem Bounds.tripleSupport_nonneg (b : Bounds) : 0 ≤ b.tripleSupport := by
  have := b.lower
  have := b.clippedComparisonConstant_pos
  have := b.tripleLinearConstant_nonneg
  unfold tripleSupport
  positivity

theorem Bounds.tripleNull_nonneg (b : Bounds) : 0 ≤ b.tripleNull := by
  have := b.lower
  have := b.blockSumConstant_nonneg
  have := tripleCutoff_pos
  unfold tripleNull
  positivity

theorem Model.triple_support_rate (h : VarianceRegime M) (η : ℝ) :
    4 * (3 * (n : ℝ) ^ 2 * (s + 1 : ℝ) *
      (b.clippedComparisonConstant * √d * M.V + b.tripleLinearConstant * √d * M.V)) /
      (n : ℝ) ^ 4 ≤ b.tripleSupport * M.V ^ 2 * M.conditionalRate η := by
  have hn := M.n_pos
  have hc := b.lower
  have hv := M.target_pos
  have hp := b.clippedComparisonConstant_pos
  have hq := b.tripleLinearConstant_nonneg
  have hs : (s : ℝ) + 1 ≤ 2 * s := by linarith [show (1 : ℝ) ≤ s by exact_mod_cast M.sparsity_pos]
  calc
    _ ≤ 4 * (3 * (n : ℝ) ^ 2 * (2 * s) *
        (b.clippedComparisonConstant * √d * M.V + b.tripleLinearConstant * √d * M.V)) /
          (n : ℝ) ^ 4 := by gcongr
    _ = 24 * (b.clippedComparisonConstant + b.tripleLinearConstant) * M.V *
        (1 / (n : ℝ)) * (s * √d / n) := by field_simp; ring
    _ ≤ 24 * (b.clippedComparisonConstant + b.tripleLinearConstant) * M.V *
        (M.V / b.c) * M.conditionalRate η := by
      have hi := M.inv_n_target
      have hr := M.rate_ge_sparse h η
      gcongr
    _ = _ := by unfold Bounds.tripleSupport; ring

theorem Model.triple_null_rate (h : VarianceRegime M) (η : ℝ) :
    4 * ((n : ℝ) ^ 3 * (M.tripleFactor η * (b.blockSumConstant * (M.D ^ 2 + M.V ^ 2)))) /
      (n : ℝ) ^ 4 ≤ b.tripleNull * M.V ^ 2 * M.conditionalRate η := by
  have hn := M.n_pos
  have hc := b.lower
  have hv := M.target_pos
  have ht := M.tripleFactor_nonneg η
  have hb := b.blockSumConstant_nonneg
  calc
    _ = 4 * (1 / (n : ℝ)) * M.tripleFactor η * (b.blockSumConstant * (M.D ^ 2 + M.V ^ 2)) := by
      field_simp
    _ ≤ 4 * (M.V / b.c) * M.tripleFactor η * (b.blockSumConstant * (M.D ^ 2 + M.V ^ 2)) := by
      have hi := M.inv_n_target
      gcongr
    _ = (M.tripleFactor η * M.V) * (4 / b.c * (b.blockSumConstant * (M.D ^ 2 + M.V ^ 2))) :=
      by ring
    _ ≤ (tripleCutoff * M.conditionalRate η) *
        (4 / b.c * (b.blockSumConstant * (M.D ^ 2 + M.V ^ 2))) :=
      mul_le_mul_of_nonneg_right (M.tripleFactor_rate h η) (by positivity)
    _ = _ := by unfold Bounds.tripleNull D; ring

/-- Display `eq: repeated index three row bound`. -/
theorem Model.threeRows_bound (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    |quadPart threeRows (M.clippedTerm δ)| ≤
      (b.tripleSupport + b.tripleNull) * M.V ^ 2 * M.conditionalRate η := by
  refine (M.threeRows_split h h1 hδ).trans ?_
  rw [mul_add, add_div, add_mul, add_mul]
  exact add_le_add (M.triple_support_rate h η) (M.triple_null_rate h η)

end TMO
