import TMO.Minimax.MatchingExperiment.MatchingLayers

open TMO
open ELU MeasureTheory Real Matrix
open scoped BigOperators

-- Two matching layers may coincide. With coefficient 1/16,
-- removing three quarters of the identity still leaves a covariance.
example {R : Type*} {n : ℕ} (e : Pairing R (Fin n)) :
    (layerCov residualMatch (1 / 16) (fun _ : Fin 2 ↦ 1) (fun _ ↦ e) -
      (3 / 4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  exact (residualLayer_lower (by norm_num) _ (by simp) _).sub_identity_psd (by norm_num)

-- A product of two laws. The bound averages the independent
-- matching labels and keeps both weight distributions explicit.
example {L n r : ℕ} [Nonempty (Pairing (Fin r) (Fin n))] (hn : 1 < n)
    {p₀ p₁ : PMF (Fin (L + 1))} {x : Fin (L + 1) → ℝ}
    (hm : MatchedMoments L x p₀.toMeasure p₁.toMeasure) (hL : 1 ≤ L)
    {A : Set (Unit → Fin n → ℝ)} (ha : MeasurableSet A) :
    let f (u : Fin 2 → Fin (L + 1)) (v : Fin 2 → Pairing (Fin r) (Fin n)) :=
      (centeredArrayLaw Unit (layerCov residualMatch (1 / 16) (x ∘ u) v)).real A
    |(∫ u, 𝔼 v, f u v ∂Measure.pi (fun _ ↦ p₁.toMeasure)) -
      ∫ u, 𝔼 v, f u v ∂Measure.pi (fun _ ↦ p₀.toMeasure)| ≤
        2 * matchingCost n 1 L (1 / 8) := by
  have ht : |(1 / 16 : ℝ) / (1 / 2)| * √(8 * Fintype.card Unit) ≤ 1 / 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    norm_num
  have hb := matchingLayers_event (Fin r) (J := Fin 2) (θ := 1 / 16) (b := 1 / 2)
    hm hL hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht ha
  norm_num at hb ⊢
  exact hb
