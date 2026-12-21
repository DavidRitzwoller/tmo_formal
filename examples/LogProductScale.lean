import TMO.Endpoint.LogProductScale

open TMO
open ELU MeasureTheory Filter Real
open scoped Topology

-- A fixed factor of two in the argument of the log is permitted.
example {T Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : Filter T} {u v : T → ℝ} {X : T → Ω → ℝ}
    (hu : ∀ t, 0 < u t) (hv : ∀ t, 0 < v t) (hl : Tendsto (fun t ↦ log (v t)⁻¹) l atTop)
    (hm : ∀ t, Measurable (X t))
    (hx : Tendsto (fun x ↦ X x.1 x.2 / u x.1)
      (probabilityFilter (Ω := fun _ : T ↦ Ω) (fun _ ↦ μ) l) (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun t ↦ μ.real
      {ω | ε < |√(X t ω * log (2 * v t)⁻¹) / √(u t * log (v t)⁻¹) - 1|}) l (𝓝 0) := by
  have hz : Tendsto (fun t ↦ √(u t * log (v t)⁻¹) / √(1 * u t * log (v t)⁻¹)) l (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with t ht
    have := hu t
    rw [one_mul, div_self (by positivity)]
  have hp : Tendsto (fun t ↦ μ.real {ω : Ω | 2 * v t ≤ 2 * v t ∧ 2 * v t ≤ 2 * v t})
      l (𝓝 1) := by
    simp
    exact tendsto_const_nhds
  simpa only [one_mul, id_eq] using probability_log_product_scale
    (Ω := fun _ : T ↦ Ω) (E := fun _ : T ↦ Ω) (D := fun _ ↦ id)
    (Y := fun t _ ↦ 2 * v t) (fun _ ↦ MeasurePreserving.id μ)
    zero_lt_one (.of_forall hu) (.of_forall hv) hl hz hm hx (by norm_num : (0 : ℝ) < 2)
    (fun _ ↦ measurable_const) hp
