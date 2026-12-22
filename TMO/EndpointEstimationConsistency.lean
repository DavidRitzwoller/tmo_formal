/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import TMO.Endpoint.EndpointQuartiles
public import TMO.Reparametrization
public import TMO.Endpoint.LogProductScale

/-!
# Theorem 5.2. Endpoint estimation consistency

The observed data have the specified model law. A pilot can be a
function of these same data or a statistic on a common probability
space. Its dependence on the data is unrestricted.
-/

@[expose] public section
open ELU MeasureTheory Filter Real
open scoped Topology
namespace TMO

variable {b : Bounds} {T : Type*} {A : ModelArray b T} {l : Filter T}
  {n d : ℕ} {η : ℝ} {Ω : T → Type*} [∀ t, MeasurableSpace (Ω t)]
  {μ : (t : T) → Measure (Ω t)} [∀ t, IsProbabilityMeasure (μ t)]

/-- Assumption `assu: pilot variance estimator`, including the positivity
in the definition of the two-sided stochastic order. -/
structure PilotRate (A : ModelArray b T) (l : Filter T) (μ : (t : T) → Measure (Ω t))
    (pilot : (t : T) → Ω t → ℝ) : Prop where
  measurable : ∀ t, Measurable (pilot t)
  positive : ∀ t, ∀ᵐ ω ∂μ t, 0 < pilot t ω
  comparable : ∃ c C : ℝ, 0 < c ∧ c < C ∧ Tendsto (fun t ↦ (μ t).real
    {ω | c * (A.law t).V ≤ pilot t ω ∧ pilot t ω ≤ C * (A.law t).V}) l (𝓝 1)

/-- Display `eq: estimated threshold endpoint`. The real square root
takes value zero on negative inputs. Positivity of its argument holds
with probability tending to one. -/
noncomputable def estimatedEndpoint (η pilot : ℝ) (Y : Data n d) :=
  √(2 * η * quartileVariance Y * log pilot⁻¹)

theorem measurable_estimatedEndpoint {E : Type*} [MeasurableSpace E]
    (hn : 0 < n) {D : E → Data n d} (hd : Measurable D)
    {p : E → ℝ} (hp : Measurable p) (η : ℝ) :
    Measurable (fun x ↦ estimatedEndpoint η (p x) (D x)) :=
  ((measurable_const.mul ((measurable_quartileVariance hn).comp hd)).mul hp.inv.log).sqrt

/-- The denominator of the relative error is strictly positive
eventually, by the endpoint comparison of Lemma 4.1(ii). -/
theorem EndpointRates.endpoint_pos (h : EndpointRates A l) (hη : 0 < η) :
    ∀ᶠ t in l, 0 < (A.law t).endpoint η := by
  filter_upwards [h.toGrowth.endpointScale_pos hη,
    (h.reparametrization_endpoint hη).eventually (lt_mem_nhds zero_lt_one)] with t hs ht
  have he : 0 < (A.law t).endpoint η / (A.law t).endpointScale η := ht
  simpa only [zero_mul] using (lt_div_iff₀ hs).mp he

/-- Theorem 5.2, `thm: threshold choice`. The denominator is the
population endpoint itself. Apply Lemma 4.1(ii) only after estimating
the two factors of its asymptotic representation. -/
theorem endpoint_estimation_consistency (h : EndpointRates A l) (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    {D : (t : T) → Ω t → Data (A.n t) (A.d t)}
    (hd : ∀ t, MeasurePreserving (D t) (μ t) (A.law t).P)
    {pilot : (t : T) → Ω t → ℝ} (hp : PilotRate A l μ pilot) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun t ↦ (μ t).real
      {ω | ε < |estimatedEndpoint η (pilot t ω) (D t ω) / (A.law t).endpoint η - 1|})
        l (𝓝 0) := by
  obtain ⟨c, C, hc, _, he⟩ := hp.comparable
  refine probability_log_product_scale (X := fun _ ↦ quartileVariance)
    (u := fun t ↦ (A.law t).v₀) (v := fun t ↦ (A.law t).V)
    (z := fun t ↦ (A.law t).endpoint η) (Y := pilot) (C := C)
    hd (mul_pos (by norm_num : (0 : ℝ) < 2) hη.1) ?_ (.of_forall fun t ↦ (A.law t).target_pos)
    h.toGrowth.log_target (h.reparametrization_endpoint hη.1) ?_
    h.quartile_variance hc hp.measurable he
  · exact (h.outcomes.eventually (eventually_gt_atTop 0)).mono fun t ht ↦ (A.law t).v₀_pos ht
  · intro t
    exact measurable_quartileVariance (by have := (A.law t).three_le; omega)

end TMO
