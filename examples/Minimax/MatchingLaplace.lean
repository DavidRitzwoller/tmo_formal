import TMO.Minimax.MatchingExperiment.Coefficients.MatchingLaplace

open TMO
open ELU MeasureTheory Real Matrix

-- Four vertices and one copy. The contrast map is allowed to
-- take inputs of a different dimension.
example {K : Type*} [Fintype K]
    {C : Matrix (Unit × (Fin 2 ⊕ Fin 2)) K ℝ}
    (hc : EuclideanBound C 1) (hz : ∀ z, ∑ i, (C *ᵥ z) ((), i) = 0)
    {L : ℕ} (hL : 1 ≤ L) {p₀ p₁ : PMF (Fin (L + 1))} {x : Fin (L + 1) → ℝ}
    (hm : MatchedMoments L x p₀.toMeasure p₁.toMeasure)
    {Q₀ Q₁ : Measure (K → ℝ)} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (h₀ : MatchingLaplace (Fin 2) C x p₀ (1 / 8) Q₀)
    (h₁ : MatchingLaplace (Fin 2) C x p₁ (1 / 8) Q₁)
    {E : Set (K → ℝ)} (he : MeasurableSet E) :
    |Q₁.real E - Q₀.real E| ≤ 1 / 8 / (L : ℝ) ^ 2 * (√4 / 3) + (1 / 2 : ℝ) ^ L := by
  let : Nonempty (Pairing (Fin 2) (Fin 2 ⊕ Fin 2)) := ⟨.refl _⟩
  have ht : |(1 : ℝ) / 8| * √(8 * Fintype.card Unit) ≤ 1 / 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    norm_num
  have hb := h₀.event h₁ hm hL hc (fun z _ ↦ hz z) (by norm_num) ht he
  norm_num at hb ⊢
  exact hb
