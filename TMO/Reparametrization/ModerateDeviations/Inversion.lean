/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Model.Asymptotics
public import TMO.Reparametrization.ScreeningContinuity
public import ELU.Asymptotics.ModerateDeviations.LogTailInversion

/-!
# From a uniform null tail estimate to the left endpoint

The ray identifies the threshold with the first point at which every
null pair satisfies the probability constraint. Lemma 4.1(ii) follows
by bracketing that point at fixed multiples of the reference scale.
-/

@[expose] public section
open Filter ELU
open scoped Topology
namespace TMO

variable {b : Bounds} {T : Type*} {A : ModelArray b T} {l : Filter T}

/-- Uniform null-pair log probability estimate at the reference scale.
The index set and the probabilities both depend on the row. -/
def ModelArray.NullModerate (A : ModelArray b T) (l : Filter T) (η : ℝ) : Prop :=
  UniformLogTail (I := fun t ↦ (A.law t).NullPair) l
    (fun t p ↦ (A.law t).selectedProb p.val.1 p.val.2)
    (fun t ↦ (A.law t).V) (fun t ↦ (A.law t).endpointScale η) η

/-- Endpoint bracketing step of Lemma 4.1(ii), with the moderate deviation
estimate kept as a separate mathematical input. -/
theorem Growth.endpoint_of_moderate (h : Growth A l) {η : ℝ} (hη : 0 < η)
    (hm : A.NullModerate l η) :
    Tendsto (fun t ↦ (A.law t).endpoint η / (A.law t).endpointScale η) l (𝓝 1) := by
  refine UniformLogTail.tendsto_endpoint hm hη ?_ (h.endpointScale_pos hη)
    (Eventually.of_forall fun t ↦ (A.law t).nullPair_nonempty) ?_
  · exact (h.target_zero.eventually (gt_mem_nhds zero_lt_one)).mono
      fun t ht ↦ ⟨(A.law t).target_pos, ht⟩
  · filter_upwards [h.outcomes.eventually (eventually_ge_atTop 2)] with t hd x hx
    let N := A.law t
    have he : N.endpoint η ≤ x ↔ x ∈ N.thresholds η := by
      rw [(N.reparametrization_ray N.three_le hd hη.le).2, Set.mem_Ici]
    rw [he]
    exact ⟨fun hh p ↦ hh.2 _ _ p.property, fun hh ↦ ⟨hx, fun i k hk ↦ hh ⟨(i, k), hk⟩⟩⟩

end TMO
