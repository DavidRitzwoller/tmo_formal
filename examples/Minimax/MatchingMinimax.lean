import TMO.Minimax.LowerBound.MatchingMinimax

open TMO
open ELU MeasureTheory Real

-- Suppose the first row is unavailable. Even an estimator using
-- all remaining rows and all d columns must incur this worst-case risk.
example {n r s L d : ℕ} [Nonempty (Pairing (Fin r) (Fin (n + 1)))]
    (hn : 2 ≤ n) (hs : 0 < s) (hL : 1 ≤ L)
    {θ : ℝ} (hθ : 0 < θ) (hw : s * θ ≤ 1 / 2)
    (hd : 2 * θ * √(8 * ((d : ℝ) + 1)) ≤ 1 / 2)
    (ha : matchingDistance (n + 1) (d + 1) s L (2 * θ) ≤ 1 / 4)
    (he : 16 * (L : ℝ) ^ 4 / s ≤ 1 / 8) :
    let f : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
    let x : Fin (L + 1) → ℝ := fun i ↦ lobatto L i
    ENNReal.ofReal ((s * θ) / (64 * (L : ℝ) ^ 2)) ≤
      minimaxRMSE
        (fun q : MatchingPoint (Fin s) (Fin r) (Fin (L + 1)) (Fin (d + 1)) (n + 1) ↦
          restrictedMatchingLaw f θ x q) (matchingTarget f θ x) := by
  intro f x
  have hx : θ / (1 / 2) = 2 * θ := by ring
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ht : |θ / (1 / 2)| ≤ 1 := by
    rw [hx, abs_of_pos (by positivity)]
    nlinarith
  have hd' : |θ / (1 / 2)| * √(8 * Fintype.card (Fin (d + 1))) ≤ 1 / 2 := by
    rw [hx, abs_of_pos (by positivity), Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    exact hd
  have h := matching_minimax f (Fin r) (Fin (d + 1)) hn le_rfl hs hL hθ
    (by norm_num : (0 : ℝ) < 1 / 2) (by linarith) ht hd' (by rwa [hx, Fintype.card_fin]) he
  exact h
