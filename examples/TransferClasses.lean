import TMO.Regret.FeasibleTransfer.TransferClasses
import ELU.Algebra.FiniteSums.SharedPairSum

open ELU TMO MeasureTheory ProbabilityTheory Finset

-- There are four ways for two distinct off-diagonal pairs to share
-- one row. The original denominator n⁴ stays in the expansion.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) (δ : ℝ) :
    quadPart threeRows (M.changeMean δ) =
      (4 * ∑ i, ∑ j, ∑ l, if i ≠ j ∧ i ≠ l ∧ j ≠ l then
        M.P[M.changeProduct δ i j i l] else 0) / (n : ℝ) ^ 4 := by
  rw [quadPart_threeRows _ (M.changeMean_left δ) (M.changeMean_right δ), Fintype.card_fin]
  rfl

-- The variance estimate suffices for calibration on the whole grid.
-- This example displays the outstanding input explicitly.
example {b : Bounds} {g : ℕ} {T : Type*} {A : ModelArray b T} {l : Filter T}
    (h : RegretRates A l) (G : Grid g) (hx : A.TransferVarianceBounds l G) :
    A.Calibration l G :=
  h.calibration_of_bank G (h.bank_bounds_of_transfer G (h.transfer_of_variance G hx))
