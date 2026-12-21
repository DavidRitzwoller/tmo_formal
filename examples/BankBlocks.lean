import TMO.Regret.OracleBank.BankBlocks
import TMO.Regret.OracleBank.BankRegime

open TMO ELU MeasureTheory Matrix
namespace BankBlockExample
variable {b : Bounds} {n d s : ℕ} (M : Model b n (d+1) s)

-- Hold the primary outcome and one auxiliary outcome out together.
-- The primary quadratic form can then switch to the common screen,
-- at exactly the conditional second moment cost.
example (δ : ℝ) (e : Fin 2 ↪ Fin (d+1+1)) (he : e 0 = 0) :
    (∫ Y, (M.populationEstimate δ Y -
      quadraticValue (M.blockWeight δ e Y) (center (Y 0))) ^ 2 ∂M.P) =
      M.anchorCost δ (singletonBlock 0) e := by
  have ht := M.anchor_cost_eq (Nat.succ_pos d) δ e 0
  rw [he, M.bankEstimate_zero] at ht
  exact ht

-- At zero cutoff every block gives the same constant mask.
example (e : Fin 2 ↪ Fin (d+1+1)) (p : Fin (d+1+1)) :
    M.anchorCost 0 (singletonBlock p) e = 0 := by
  have he (Y : Data n (d+1)) :
      M.blockWeight 0 (singletonBlock p) Y = M.blockWeight 0 e Y := by
    ext i k
    simp [Model.blockWeight, Model.blockMask, blockIndicator, abs_nonneg]
  simp [Model.anchorCost, he, quadraticCost, quadraticVariance]

end BankBlockExample
