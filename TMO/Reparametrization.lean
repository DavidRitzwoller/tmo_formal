/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Reparametrization.ProjectionStability.NullProjection
public import TMO.Reparametrization.ModerateDeviations.UnconditionalRate

/-!
# Reparametrization

Lemma 4.1, labeled `lem: selected set characterization`. The finite
statement includes index zero. In the asymptotic statement the positive
index stays fixed while both dimensions tend to infinity.
-/

@[expose] public section
open Filter
open scoped Topology
namespace TMO

variable {b : Bounds} {T : Type*} {A : ModelArray b T} {l : Filter T} {η : ℝ}

/-- Uniform logarithmic tail approximation over every ordered null pair. -/
theorem EndpointRates.nullModerate (h : EndpointRates A l) (hη : 0 < η) :
    A.NullModerate l η :=
  h.nullModerate_of_stability h.toGrowth.projection_stability hη

/-- Part (ii) with the endpoint defined as the infimum of the finite ray. -/
theorem EndpointRates.reparametrization_endpoint (h : EndpointRates A l) (hη : 0 < η) :
    Tendsto (fun t ↦ (A.law t).endpoint η / (A.law t).endpointScale η) l (𝓝 1) :=
  h.toGrowth.endpoint_of_moderate hη (h.nullModerate hη)

/-- Lemma 4.1, parts (i) and (ii). The two displays are
`eq: selected threshold ray` and `eq: selected threshold endpoint`. -/
theorem reparametrization :
    (∀ {B : Bounds} {n d s : ℕ} (M : Model B n d s), 3 ≤ n → 2 ≤ d → ∀ η : ℝ, 0 ≤ η →
      (M.thresholds η).Nonempty ∧ M.thresholds η = Set.Ici (M.endpoint η)) ∧
    (∀ {B : Bounds} {S : Type*} {D : ModelArray B S} {f : Filter S},
      EndpointRates D f → ∀ η : ℝ, 0 < η →
        Tendsto (fun t ↦ (D.law t).endpoint η / (D.law t).endpointScale η) f (𝓝 1)) :=
  ⟨fun M hn hd _ hη ↦ M.reparametrization_ray hn hd hη,
   fun h _ hη ↦ h.reparametrization_endpoint hη⟩

end TMO
