/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Endpoint.EndpointTransfer

/-!
# Gaussian quartile calibration of the endpoint variance
-/

@[expose] public section
open ELU Filter MeasureTheory
open scoped Topology
namespace TMO

variable {b : Bounds} {T : Type*} {A : ModelArray b T} {l : Filter T} {n d : ℕ}

/-- The squared interquartile range divided by the squared standard
Gaussian interquartile range. Empirical quantiles are lower inverses of
the empirical CDF with weak cutoffs. -/
noncomputable def quartileVariance (Y : Data n d) :=
  gaussianIQRVariance (endpointScores Y)

theorem measurable_quartileVariance (hn : 0 < n) :
    Measurable (quartileVariance (n := n) (d := d)) := by
  let : NeZero n := ⟨hn.ne'⟩
  exact measurable_gaussianIQRVariance (Y := endpointScores)
    (fun p ↦ measurable_screening 0 p.1 p.2)

/-- Infer the two empirical quartiles and the squared scale from the
feasible distribution at fixed standardized cutoffs. -/
theorem EndpointRates.quartile_variance (h : EndpointRates A l) :
    Tendsto (fun z ↦ quartileVariance z.2 / (A.law z.1).v₀)
      (probabilityFilter (fun t ↦ (A.law t).P) l) (𝓝 1) := by
  let : ∀ z : (Σ t, Data (A.n t) (A.d t)), Nonempty (Fin (A.n z.1) × Fin (A.n z.1)) := by
    intro z
    let i : Fin (A.n z.1) := ⟨0, by have := (A.law z.1).three_le; omega⟩
    exact ⟨(i, i)⟩
  have hv : ∀ᶠ t in l, 0 < (A.law t).v₀ :=
    (h.outcomes.eventually (eventually_gt_atTop 0)).mono fun t ht ↦ (A.law t).v₀_pos ht
  unfold quartileVariance
  refine tendsto_gaussianIQRVariance (T := Σ t, Data (A.n t) (A.d t))
    (l := probabilityFilter (fun t ↦ (A.law t).P) l)
    (J := fun z ↦ Fin (A.n z.1) × Fin (A.n z.1)) (X := fun z ↦ endpointScores z.2)
    (v := fun z ↦ (A.law z.1).v₀)
    ((probabilityFilter_index (fun t ↦ (A.law t).P) l).eventually hv) ?_
  intro x
  exact h.feasible_cdf x

end TMO
