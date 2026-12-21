import TMO.Minimax.MatchingExperiment.Coefficients.MatchCoefficient
import TMO.Minimax.MatchingExperiment.Coefficients.MatchingTrace

open TMO
open ELU Real
open scoped BigOperators

-- A single edge. At every order the coefficient is exact.
example (j : ℕ) :
    matchCoeff (Fin 1) j
      (purePower (fun _ : Unit × (Fin 1 ⊕ Fin 1) ↦ 1) (j + j)) =
    1 / (j.factorial : ℝ) := by
  let : Nonempty (Pairing (Fin 1) (Fin 1 ⊕ Fin 1)) := ⟨.refl _⟩
  rw [matchCoeff_pure]
  simp [matchForm]
