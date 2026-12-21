import TMO.Minimax.MatchingExperiment.Priors.MatchingDistance

open TMO
open ELU MeasureTheory Real

-- Once all other constants are fixed, the comparison depends on
-- the ambient law only through the dimensions, layer count and amplitude.
example {n r L s : ℕ} [Nonempty (Pairing (Fin r) (Fin n))]
    [MeasurableSpace (Pairing (Fin r) (Fin n))]
    [MeasurableSingletonClass (Pairing (Fin r) (Fin n))]
    {x : Fin (L + 1) → ℝ} {p₀ p₁ : PMF (Fin (L + 1))}
    (hm : MatchedMoments L x p₀.toMeasure p₁.toMeasure)
    (hL : 1 ≤ L) (hn : 1 < n) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / 16) (hs : s * θ ≤ 1 / 4)
    {A : Set (Unit → Fin n → ℝ)} (ha : MeasurableSet A) :
    let g (p : PMF (Fin (L + 1))) := ∫ q, (matchingLaw θ x q).real A
      ∂matchingPrior (Fin s) (Fin r) Unit n p
    |g p₁ - g p₀| ≤ matchingDistance n 1 s L (θ / (1 / 2)) := by
  have ht : |θ / (1 / 2)| * √(8 * Fintype.card Unit) ≤ 1 / 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    norm_num
    nlinarith
  have hb := matchingPrior_event (J := Fin s) (R := Fin r) hm hL hn hθ
    (by norm_num : (0 : ℝ) < 1 / 2) (by rw [Fintype.card_fin]; linarith)
    (by rw [abs_of_nonneg (by positivity)]; linarith) ht ha
  simpa using hb

-- With positive unit weights the total contribution is one per layer.
example {n r s : ℕ} (v : Fin s → Pairing (Fin r) (Fin n)) (θ : ℝ) (i : Fin n) :
    ∑ j, matchingCov θ (fun _ ↦ 1) v i j = 1 + θ * s := by
  rw [matchingLayers_row]
  simp
