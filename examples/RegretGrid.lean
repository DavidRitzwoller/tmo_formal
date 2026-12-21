import TMO.Regret.Grid.GridBias
import TMO.Regret.Selector.SampleSeparation
import Mathlib.Tactic.FinCases

open TMO ELU MeasureTheory Finset
namespace RegretExample

noncomputable def twoPoint : Grid 2 where
  size := le_rfl
  η := ![1 / 2, 1]
  ordered := by
    intro i j h
    have hij : i = 0 ∧ j = 1 := by omega
    rw [hij.1, hij.2]
    norm_num
  range := by
    intro i
    fin_cases i <;> norm_num

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

-- Scores coincide on an all-zero data array. The last index wins
-- even with the total quotient convention for sample correlations.
example : M.selector twoPoint 0 = 1 := by
  have he (j : Fin (d+1)) (δ : ℝ) : estimate (0 : Data n d) j δ = 0 := by
    simp [estimate, center, sampleMean]
  have hs (k) : M.score twoPoint 0 k = 0 := by
    simp [Model.score, penalty, weightedRMS, sampleMean, he]
  apply (M.selector_eq_iff _ _ _).mpr
  exact ⟨by simp [hs], fun j hj ↦ False.elim (by omega)⟩

-- Nonnegative spatial correlations imply the signed-tail hypothesis.
example (ha : ∀ i k, 0 ≤ M.units.mat i k) (hd : 0 < d) (δ : ℝ) :
    M.B δ ∈ Set.Icc (-M.V) 0 := by
  apply M.B_nonpos _ hd
  intro t _
  constructor
  · apply div_nonneg _ (sq_nonneg _)
    exact sum_nonneg fun i _ ↦ sum_nonneg fun k _ ↦ by split <;> simp [ha]
  · refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    exact sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦ by split <;> simp [ha]

end RegretExample
