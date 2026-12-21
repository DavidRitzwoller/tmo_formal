import TMO.Regret.OracleBank.ContrastProbability

open TMO MeasureTheory ProbabilityTheory ELU Real

-- Bound the integrated conditional variance at the primary screen using
-- the selection probability and a remainder quadratic in the regret rate.
example {b : Bounds} {n d s : ℕ} {M : Model b n d s} (h : BankRegime M)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    (∫ Y, M.bankScale δ Y ^ 2 ∂M.P) ≤
      b.bankVarianceFactor * M.V ^ 2 * (M.H δ 1 0 + M.regretRate ^ 2) := by
  have he := (M.blockWeight_choice δ (singletonBlock 0)).variance_decomposition
    M.primary_vector M.centered_psd (M.primary_weight_independent δ)
  have hb := h.member_variance hδ 0
  rw [show M.bankEstimate 0 δ = _ from funext (M.bankEstimate_quadratic h.outcomes 0 δ)] at hb
  simp_rw [M.bankScale_sq h.outcomes]
  exact (le_add_of_nonneg_left (variance_nonneg _ _)).trans (he.symm.le.trans hb)
