import TMO.Regret.SelectionComparison.AnchorCrossing

open ELU TMO MeasureTheory

-- At a null pair the screen after removing a block selects with
-- probability at most twice the reference probability plus an error
-- quadratic in the regret rate.
example {b : Bounds} {n d s m : ℕ} {M : Model b n d s} (h : BankRegime M)
    {δ : ℝ} (hd : δ ∈ Set.Icc (0 : ℝ) (1 / 4)) (e : Fin m ↪ Fin (d + 1))
    (i k : Fin n) (h0 : M.units.mat i k = 0) :
    M.P.real (M.anchorEvent δ e i k) ≤
      2 * M.H δ 1 0 + b.crossSecond m (1 / 8) * M.regretRate ^ 2 := by
  have ht := h.anchor_null hd e i k h0 (α := 1 / 8) (by norm_num) (by norm_num)
  have hv := (le_abs_self _).trans ((abs_measureReal_sub_le_measureReal_symmDiff
    (M.measurable_anchorEvent δ e i k).nullMeasurableSet
    (M.populationEvent_measurable δ i k).nullMeasurableSet).trans ht)
  rw [M.population_null δ i k h0] at hv
  linarith
