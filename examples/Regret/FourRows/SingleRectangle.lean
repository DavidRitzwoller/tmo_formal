import TMO.Regret.FeasibleTransfer.FourRows.Rectangles.SingleRectangle
import Mathlib.Tactic.Linarith

open TMO
open ELU

-- The contribution of a zero initial correlation is quadratic in the displacement.
example {d : ℕ} (w v : Fin d → ℝ) (δ ε : ℝ) (k : Fin 2 × Fin 2)
    {c e x y z : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (he : 0 ≤ e) (hs : e ≤ c / 64)
    (hx : |x| ≤ e) (hy : |y| ≤ e) (hz : |z| ≤ e) :
    let E := weightedGramEvent w δ (0 : Fin 2) 1
    let F := weightedGramEvent v ε (0 : Fin 2) 1
    |entryRectangle E F k x y z 0| ≤ 24 * crossConstant (c / 4) (1 + c / 256) * e ^ 2 := by
  have s : PairScale (c / 4) (1 + c / 256) e :=
    ⟨by linarith, by linarith, by linarith, he, by linarith⟩
  have h := entryRectangle_bound s (show |(0 : ℝ)| ≤ 1 - 4 * (c / 4) by rw [abs_zero]; linarith)
    (by simpa using hx) (by simpa using hy) (by simpa using hz) k
    (measurableSet_weightedGramEvent w δ (0 : Fin 2) 1)
    (measurableSet_weightedGramEvent v ε (0 : Fin 2) 1) (rowSignInvariant_weightedGramEvent _ _ _ _)
  simpa [sq, mul_assoc] using h
