/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalRate
public import TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.TripleRate
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Repeated-index contribution to the mean conditional variance
-/

@[expose] public section
open ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {η δ : ℝ}

noncomputable def Bounds.repeatedConstant (b : Bounds) : ℝ :=
  2 * b.diagonalRowConstant / b.c ^ 2 +
    2 * ((4 * b.C ^ 2) ^ 2 + b.nullBlockConstant) / b.c ^ 2 +
    (b.tripleSupport + b.tripleNull)

theorem Bounds.repeatedConstant_nonneg (b : Bounds) : 0 ≤ b.repeatedConstant := by
  have := b.diagonalRowConstant_nonneg
  have := b.nullBlockConstant_nonneg
  have := b.tripleSupport_nonneg
  have := b.tripleNull_nonneg
  unfold repeatedConstant
  positivity

/-- End of the proof for the second covariance class. -/
theorem Model.classTwo_bound (h : VarianceRegime M) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    |M.classTwo δ| ≤ b.repeatedConstant * M.V ^ 2 * M.conditionalRate η := by
  have hs := M.rate_ge_sparse h η
  have hf := M.rate_ge_floor h η
  have hc := b.diagonalRowConstant_nonneg
  have hb := b.nullBlockConstant_nonneg
  have hdiag := M.diagonal_pair_bound h h0 h1 hδ
  have heq := M.equal_pair_bound h h1 hδ
  have ht := M.threeRows_bound h h1 hδ
  rw [M.classTwo_decomposition]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add hdiag heq)) ht).trans ?_)
  calc
    _ ≤ 2 * (M.V / b.c) ^ 2 * (b.diagonalRowConstant * M.conditionalRate η) +
        2 * (M.V / b.c) ^ 2 * ((4 * b.C ^ 2) ^ 2 * M.conditionalRate η +
          b.nullBlockConstant * M.conditionalRate η) +
        (b.tripleSupport + b.tripleNull) * M.V ^ 2 * M.conditionalRate η := by gcongr
    _ = _ := by unfold Bounds.repeatedConstant; ring

end TMO
