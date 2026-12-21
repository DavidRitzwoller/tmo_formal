import TMO.Regret.Calibration.BankCalibration

open TMO ELU Matrix Finset Real
namespace BankExample
variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) (Y : Data n d)

-- At zero threshold all ordered pairs, including diagonals, are selected.
-- Centering then cancels the oracle and feasible estimates for every outcome.
example (j : Fin (d + 1)) : M.bankEstimate j 0 Y = estimate Y j 0 := by
  rw [estimate_zero]
  simp only [Model.bankEstimate, quadraticValue, bankMatrix, Matrix.of_apply,
    abs_nonneg, ite_true, one_mul, ← mul_sum, sum_center, mul_zero, sum_const_zero, zero_div]

-- The conditional scale can vanish. Both conditional formulas still apply.
example : M.bankTrace 0 Y = 0 ∧ M.bankScale 0 Y = 0 := by
  have h : M.bankScreen 0 Y * M.centeredCov = 0 := by
    ext i k
    simp only [Model.bankScreen, bankMatrix, Matrix.mul_apply, Matrix.of_apply,
      abs_nonneg, ite_true, one_mul, Matrix.zero_apply]
    exact (sum_congr rfl fun j _ ↦ M.centered_symm j k).trans (M.centered_row_sum k)
  simp [Model.bankTrace, Model.bankScale, h]

end BankExample
