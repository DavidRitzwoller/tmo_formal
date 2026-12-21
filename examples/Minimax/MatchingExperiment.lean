import TMO.Minimax.MatchingExperiment.MatchingBackground

open TMO
open ELU MeasureTheory Matrix Real
open scoped BigOperators

-- The identity background and any additional independent covariance.
example {n r L : ℕ} [Nonempty (Pairing (Fin r) (Fin n))]
    {B : Matrix (Fin n) (Fin n) ℝ} (hp : B.PosSemidef)
    {p₀ p₁ : PMF (Fin (L + 1))} {x : Fin (L + 1) → ℝ}
    (hm : MatchedMoments L x p₀.toMeasure p₁.toMeasure) (hL : 1 ≤ L) (hn : 1 < n)
    {A : Set (Unit → Fin n → ℝ)} (ha : MeasurableSet A) :
    let f (e : Pairing (Fin r) (Fin n)) (i : Fin (L + 1)) :=
      (centeredArrayLaw Unit (B + 1 + (1 / 8 * x i) • residualMatch e)).real A
    |(𝔼 e, ∫ i, f e i ∂p₁.toMeasure) - (𝔼 e, ∫ i, f e i ∂p₀.toMeasure)| ≤
      matchingCost n 1 L (1 / 8) := by
  have ht : |(1 / 8 : ℝ) / 1| * √(8 * Fintype.card Unit) ≤ 1 / 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    norm_num
  simpa using matching_background (Fin r) (θ := 1 / 8) (b := 1) (B := B + 1)
    hm hL hn one_pos (by simpa using hp) (by norm_num) ht ha
