import TMO.Minimax.MinimaxRisk

open ELU TMO MeasureTheory
open scoped ENNReal

-- A common deterministic threshold gives one candidate estimator
-- for the entire class of laws.
example (b : Bounds) (n d s : ℕ) (δ : ℝ) :
    minimaxRisk b n d s ≤ ⨆ M : Model b n d s, ENNReal.ofReal (M.risk δ) := by
  rw [minimaxRisk_eq]
  refine iInf_le_of_le ⟨fun Y ↦ estimate Y 0 δ, measurable_estimate 0 δ⟩ ?_
  exact iSup_mono fun M ↦ (M.relativeRisk_estimate δ).le
