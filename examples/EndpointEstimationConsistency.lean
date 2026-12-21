import TMO.EndpointEstimationConsistency

open TMO ELU MeasureTheory Filter Real
open scoped Topology

-- Use the observed data alone, η = 1 and a pilot between one half
-- and twice V with probability tending to one. The pilot may depend
-- on the very same scores used in the quartiles.
example {b : Bounds} {T : Type*} {A : ModelArray b T} {l : Filter T}
    (h : EndpointRates A l) (pilot : (t : T) → Data (A.n t) (A.d t) → ℝ)
    (hm : ∀ t, Measurable (pilot t)) (hp : ∀ t, ∀ᵐ Y ∂(A.law t).P, 0 < pilot t Y)
    (hc : Tendsto (fun t ↦ (A.law t).P.real
      {Y | (A.law t).V / 2 ≤ pilot t Y ∧ pilot t Y ≤ 2 * (A.law t).V}) l (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t ↦ (A.law t).P.real {Y |
      ε < |√(2 * quartileVariance Y * log (pilot t Y)⁻¹) / (A.law t).endpoint 1 - 1|})
      l (𝓝 0) := by
  have hrate : PilotRate A l (fun t ↦ (A.law t).P) pilot := by
    refine ⟨hm, hp, 1 / 2, 2, by norm_num, by norm_num, ?_⟩
    simpa only [one_div, div_eq_inv_mul, mul_one] using hc
  simpa only [estimatedEndpoint, mul_one, id_eq] using
    endpoint_estimation_consistency h (η := 1) ⟨zero_lt_one, le_rfl⟩
      (D := fun _ ↦ id) (fun t ↦ MeasurePreserving.id (A.law t).P) hrate ε hε

-- The actual scores in the lower inverse include all ordered pairs.
example {n d : ℕ} (Y : Data n d) (x : ℝ) :
    empiricalCDF (endpointScores Y) x =
      (∑ i, ∑ k, if screening Y 0 i k ≤ x then (1 : ℝ) else 0) / (n : ℝ) ^ 2 := by
  rw [empiricalCDF_pair, Fintype.card_fin]
  rfl
