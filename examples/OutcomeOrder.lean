import TMO.Regret.FeasibleTransfer.CoupledScreen

open TMO MeasureTheory ProbabilityTheory ELU

-- Every member of the bank can use a common error bound proved for
-- the first column. The threshold is kept fixed in the relabeling.
example {b : Bounds} {n d s : ℕ} {M : Model b n d s} {δ K : ℝ}
    (h : BankRegime M) (hv : VarianceRegime M)
    (he : ∀ N : Model b n d s, BankRegime N → VarianceRegime N →
      (∫ Y, (estimate Y 0 δ - N.populationEstimate δ Y) ^ 2 ∂N.P) ≤
        K * N.V ^ 2 * N.regretRate ^ 2) (j : Fin (d + 1)) :
    (∫ Y, (estimate Y j δ - M.bankEstimate j δ Y) ^ 2 ∂M.P) ≤
      K * M.V ^ 2 * M.regretRate ^ 2 := by
  rw [M.ordered_error_sq]
  exact he (M.withPrimary j) (h.withPrimary j) (hv.withPrimary j)
