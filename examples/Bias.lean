import TMO.Bias.Residualization.WeakSelection
import TMO.Bias.RarePairs.NullOutside
import TMO.Bias.Residualization.FeasibleDecomposition
import Mathlib.Tactic.Abel
import TMO.Bias.Decomposition.BiasReduction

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

-- The entire scale correction vanishes at zero because the true
-- reference probability is constant, even as the scale varies.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) :
    M.β 0 = 0 ∧ M.β 0 * M.nullScale = 0 := by
  have he : M.β 0 = 0 := by
    simp [Model.β, Model.H, ELU.gaussianGramTail, abs_nonneg]
  exact ⟨he, by rw [he, zero_mul]⟩

-- Every null pair satisfies the weak-pair estimate.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) (hd : 1 ≤ d)
    (hv : M.D ≤ 1 / 8) (p : M.NullPair) (δ : ℝ) :
    |M.S p.val.1 p.val.2 δ| ≤ 768 * b.firstR * (M.V * Real.sqrt d) := by
  rw [M.S_eq_change_H]
  exact (ELU.abs_integral_mul_le_abs _ _ _).trans
    (M.weak_selection hd hv _ _ (by rw [p.property]; norm_num) δ)
