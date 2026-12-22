/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.Rates.ProductScale
public import ELU.Asymptotics.StochasticOrder.ProbabilityLog
public import ELU.Asymptotics.StochasticOrder.ProbabilityPullback

/-!
# Estimating a square root with a logarithmic factor
-/

@[expose] public section
open MeasureTheory Filter Real
open scoped Topology
open ELU
namespace TMO

variable {T : Type*} {Ω E : T → Type*} [∀ t, MeasurableSpace (Ω t)]
  [∀ t, MeasurableSpace (E t)] {μ : (t : T) → Measure (Ω t)}
  {ν : (t : T) → Measure (E t)} [∀ t, IsProbabilityMeasure (μ t)]
  [∀ t, IsProbabilityMeasure (ν t)] {l : Filter T} {a c C : ℝ}
  {u v z : T → ℝ} {X : (t : T) → E t → ℝ}
  {D : (t : T) → Ω t → E t} {Y : (t : T) → Ω t → ℝ}

/-- Estimate the first factor consistently and the argument of the
logarithm within fixed positive factors with probability tending to one.
The second statistic may use the same data and other information. -/
theorem probability_log_product_scale
    (hd : ∀ t, MeasurePreserving (D t) (μ t) (ν t)) (ha : 0 < a)
    (hu : ∀ᶠ t in l, 0 < u t) (hv : ∀ᶠ t in l, 0 < v t)
    (hl : Tendsto (fun t ↦ log (v t)⁻¹) l atTop)
    (hz : Tendsto (fun t ↦ z t / √(a * u t * log (v t)⁻¹)) l (𝓝 1))
    (hm : ∀ t, Measurable (X t))
    (hx : Tendsto (fun x ↦ X x.1 x.2 / u x.1) (probabilityFilter ν l) (𝓝 1))
    (hc : 0 < c) (hy : ∀ t, Measurable (Y t))
    (hp : Tendsto (fun t ↦ (μ t).real {ω | c * v t ≤ Y t ω ∧ Y t ω ≤ C * v t}) l (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun t ↦ (μ t).real
      {ω | ε < |√(a * X t (D t ω) * log (Y t ω)⁻¹) / z t - 1|}) l (𝓝 0) := by
  have hi := probabilityFilter_index μ l
  have h1 := tendsto_probabilityFilter_pullback hd
    (X := fun t y ↦ X t y / u t) (fun t ↦ (hm t).div_const _) hx
  have h2 := probability_log_inv_ratio hv hl hc hy hp
  refine (tendsto_probabilityFilter_iff μ l
    (X := fun x ↦ √(a * X x.1 (D x.1 x.2) * log (Y x.1 x.2)⁻¹) / z x.1)).mp ?_
  exact tendsto_sqrt_product_ratio (l := probabilityFilter μ l) (a := fun _ ↦ a)
    (u := fun x ↦ u x.1)
    (v := fun x ↦ log (v x.1)⁻¹) (x := fun x ↦ X x.1 (D x.1 x.2))
    (y := fun x ↦ log (Y x.1 x.2)⁻¹) (z := fun x ↦ z x.1)
    (.of_forall fun _ ↦ ha) (hi.eventually hu)
    (hi.eventually (hl.eventually (eventually_gt_atTop 0)))
    h1 h2 (hz.comp hi)

end TMO
