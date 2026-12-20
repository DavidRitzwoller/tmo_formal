/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import TMO.ScreeningContinuity
public import ELU.Probability.LogTailInversion
import Mathlib.Tactic.Positivity

/-!
# Varying models and endpoint rates

The index can describe an ordinary sequence or a family of admissible
laws with a joint limiting filter. The two dimensions vary separately.
All rows satisfy the same model bounds.
-/

@[expose] public section
open MeasureTheory Filter Real ELU Finset
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} {T : Type*} (M : Model b n d s)

/-- Ordered null pairs in the maximum defining the threshold set. -/
abbrev Model.NullPair := {p : Fin n × Fin n // M.units.mat p.1 p.2 = 0}

/-- The sparsity assumption makes the null-pair index nonempty in every row. -/
theorem Model.nullPair_nonempty : Nonempty M.NullPair := by
  let i : Fin n := ⟨0, by have := M.three_le; omega⟩
  obtain ⟨k, _, hk⟩ := M.exists_null i
  exact ⟨⟨(i, k), hk⟩⟩

/-- Positive auxiliary Frobenius scale as soon as one auxiliary is present. -/
theorem Model.v₀_pos (hd : 0 < d) : 0 < M.v₀ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine div_pos (sum_pos (fun j _ ↦ ?_) univ_nonempty) (by positivity)
  refine sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, mem_univ _, ?_⟩
  rw [M.outcomes.diagonal, one_pow]
  exact zero_lt_one

/-- Leading term in the display labeled `eq: selected threshold endpoint`. -/
noncomputable def Model.endpointScale (η : ℝ) : ℝ :=
  √(2 * η * M.v₀ * log M.V⁻¹)

/-- An array of laws under common conditioning and balance constants. -/
structure ModelArray (b : Bounds) (T : Type*) where
  n : T → ℕ
  d : T → ℕ
  s : T → ℕ
  law : (t : T) → Model b (n t) (d t) (s t)

/-- Divergence of both dimensions with no relation imposed between them. -/
structure Growth (A : ModelArray b T) (l : Filter T) : Prop where
  units : Tendsto A.n l atTop
  outcomes : Tendsto A.d l atTop

/-- The three limits in Lemma 4.1(ii). -/
structure EndpointRates (A : ModelArray b T) (l : Filter T) : Prop extends Growth A l where
  sparse : Tendsto (fun t ↦ (A.s t : ℝ) / A.n t) l (𝓝 0)
  projection : Tendsto (fun t ↦ (A.d t : ℝ) * (A.law t).V ^ 2 * log (A.law t).V⁻¹)
    l (𝓝 0)
  moderate : Tendsto (fun t ↦ log (A.law t).V⁻¹ / A.d t) l (𝓝 0)

variable {A : ModelArray b T} {l : Filter T}

/-- The target converges to zero by the covariance upper bound. -/
theorem Growth.target_zero (h : Growth A l) : Tendsto (fun t ↦ (A.law t).V) l (𝓝 0) := by
  have hn : Tendsto (fun t ↦ (A.n t : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.units
  exact squeeze_zero (fun t ↦ (A.law t).target_pos.le) (fun t ↦ (A.law t).target_bounds.2)
    (hn.const_div_atTop b.C)

/-- The inverse target diverges with the number of units. -/
theorem Growth.target_inv (h : Growth A l) : Tendsto (fun t ↦ (A.law t).V⁻¹) l atTop :=
  tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h.target_zero, Eventually.of_forall fun t ↦
      (A.law t).target_pos⟩)

/-- The log inverse variance is an admissible diverging speed. -/
theorem Growth.log_target (h : Growth A l) :
    Tendsto (fun t ↦ log (A.law t).V⁻¹) l atTop :=
  tendsto_log_atTop.comp h.target_inv

/-- The endpoint comparison scale is eventually strictly positive. -/
theorem Growth.endpointScale_pos (h : Growth A l) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in l, 0 < (A.law t).endpointScale η := by
  filter_upwards [h.outcomes.eventually (eventually_gt_atTop 0),
    h.log_target.eventually (eventually_gt_atTop 0)] with t hd ht
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num) hη)
    ((A.law t).v₀_pos hd)) ht)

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
