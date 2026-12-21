import TMO.FeasibleDecomposition
import Mathlib.Tactic.Abel
import TMO.BiasReduction

open TMO MeasureTheory ProbabilityTheory

-- At zero every ordered pair is retained by both rules. The exact
-- bias and the Gaussian expression equal minus the target, and the
-- signed correction is zero. This threshold belongs to the ray at zero.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) :
    0 ∈ M.thresholds 0 ∧ M.bias 0 = -M.V ∧ M.B 0 = -M.V ∧ M.correction 0 = 0 := by
  have ht (m v : ℝ) : gaussianTail 0 m v = 1 := by
    simp [gaussianTail, abs_nonneg]
  refine ⟨⟨le_rfl, fun i k _ ↦ ?_⟩, ?_, ?_, ?_⟩
  · rw [Real.rpow_zero]
    exact measureReal_le_one
  · simp [Model.bias, estimate_zero]
  · simp [Model.B, Model.Q, ht, Model.V, Finset.sum_neg_distrib, neg_div]
  · simp [Model.correction, Model.S, Set.indicator, abs_nonneg]

-- At zero even a singular block is retained with probability one.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) (i k : Fin n)
    (Y : Data n d) : M.ΔH i k 0 Y = 0 := by
  simp [Model.ΔH, Model.H, ELU.gaussianGramTail, abs_nonneg]

-- The expansion into three terms is exact for every threshold.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) (δ : ℝ) :
    M.bias δ - M.B δ =
      M.centeringError δ + M.tailError δ +
        (M.β δ * M.nullScale + M.sparseEffect δ + M.nullEffect δ) := by
  rw [← M.feasible_decomposition, ← M.bias_decomposition]
  abel
