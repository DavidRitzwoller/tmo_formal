import TMO.Minimax.MatchingExperiment.RestrictedExperiment

open TMO
open ELU MeasureTheory

-- Lose one vertex from a perfect matching. Each layer loses
-- exactly two directed entries.
example {R : Type*} {s n : ℕ} (v : Fin s → Pairing R (Fin (n + 1)))
    (w : Fin s → ℝ) (θ : ℝ) :
    let f : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
    (∑ i, ∑ k, restrictedMatchingCov f θ w v i k) =
      (n : ℝ) + (n - 1 : ℝ) * θ * ∑ j, w j := by
  intro f
  rw [restrictedMatchingCov_total _ _ _ _ le_rfl, Nat.cast_add, Nat.cast_one]
  ring
