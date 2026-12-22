/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Reparametrization.ModerateDeviations.ConditionalRate
public import TMO.Reparametrization.ModerateDeviations.Inversion
public import ELU.Asymptotics.ModerateDeviations.ConditionalLogRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing conditioning in the null screening estimate

Apply the uniform conditional estimate on the disjoint union of the
projection events. The complement is controlled using the power in
the proof of the feasible null moderate deviation lemma.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Filter Real
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} {T : Type*} {A : ModelArray b T} {l : Filter T}
    {K η κ : ℝ}

/-- Evaluate the feasible probability using the almost sure projection identity. -/
theorem Model.selectedProb_projected (M : Model b n d s) (i k : Fin n) (δ : ℝ) :
    M.selectedProb i k δ =
      M.P.real {Y | δ ≤ |projectedScreen (primary Y) (M.oracle Y) i k|} := by
  apply measureReal_congr
  filter_upwards [M.ae_goodPrimary] with Y hy
  change (δ ≤ |screening Y 0 i k|) ↔ _
  rw [M.screening_eq_projected Y hy.2.1]

/-- The unconditional probability sandwich at any varying ordered pair
whose projection event has sufficiently small failure probability. -/
theorem EndpointRates.rate_of_exception (h : EndpointRates A l)
    (hη : 0 < η) (hκ : 0 < κ) (i k : (t : T) → Fin (A.n t))
    (hb : ∀ᶠ t in l, (A.law t).projectionFailure K (i t) (k t) ≤ 1 / 2 ∧
      (A.law t).projectionFailure K (i t) (k t) ≤
        exp (-(κ ^ 2 * η) * log (A.law t).V⁻¹)) :
    LogRate l (fun t ↦ (A.law t).selectedProb (i t) (k t) (κ * (A.law t).endpointScale η))
      (fun t ↦ log (A.law t).V⁻¹) (κ ^ 2 * η) := by
  let G := fun t ↦ (A.law t).projectionEvent K (i t) (k t)
  let S := Σ t, G t
  let f : S → T := fun z ↦ z.1
  let R : ScreeningRows (A.reindex f) :=
    ⟨fun z ↦ z.2.val, fun z ↦ i z.1, fun z ↦ k z.1⟩
  have he : R.Stable (l.comap f) K := Eventually.of_forall fun z ↦ z.2.property
  have hr := he.conditional_rate (h.reindex (f := f) tendsto_comap) hη hκ
  simp only [Model.selectedProb_projected]
  refine logRate_of_indep_sections (Ω := fun t ↦ Data (A.n t) (A.d t))
    (E := fun t ↦ Fin (A.n t) → ℝ) (F := fun t ↦ Fin (A.d t) → Fin (A.n t) → ℝ)
    (μ := fun t ↦ (A.law t).P) (X := fun _ ↦ primary) (Y := fun t ↦ (A.law t).oracle)
    (G := G) h.toGrowth.log_target
    (fun t ↦ ((A.law t).centered_array.joint.eval 0).aemeasurable)
    (fun t ↦ (A.law t).oracle_regression.1.joint.aemeasurable)
    (fun t ↦ (A.law t).oracle_regression.2.symm)
    (fun t z ↦ κ * (A.law t).endpointScale η ≤ |projectedScreen z.1 z.2 (i t) (k t)|)
    (fun t ↦ measurableSet_le measurable_const (measurable_projectedScreen (i t) (k t)).norm)
    (fun t ↦ (A.law t).measurable_projectionEvent K (i t) (k t)) hb hr

/-- At power κ²η + 1 the exceptional probability can be dropped at the
desired logarithmic rate, uniformly over null pairs. -/
theorem ModelArray.ProjectionStability.exception (hs : A.ProjectionStability l)
    (h : Growth A l) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ K : ℝ, ∀ᶠ t in l, ∀ p : (A.law t).NullPair,
      (A.law t).projectionFailure K p.val.1 p.val.2 ≤ 1 / 2 ∧
      (A.law t).projectionFailure K p.val.1 p.val.2 ≤
        exp (-(κ ^ 2 * η) * log (A.law t).V⁻¹) := by
  let a := κ ^ 2 * η
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨K, _, hk⟩ := hs (a + 1) (by positivity)
  refine ⟨K, ?_⟩
  filter_upwards [hk (1 / 2) (by norm_num), h.target_zero.eventually
    (gt_mem_nhds zero_lt_one)] with t ht hv p
  have hp := (A.law t).target_pos
  have h₁ := Real.rpow_le_one hp.le hv.le (show 0 ≤ a + 1 by positivity)
  have h₂ := Real.rpow_le_rpow_of_exponent_ge hp hv.le (le_add_of_nonneg_right zero_le_one :
    a ≤ a + 1)
  have he : exp (-(κ ^ 2 * η) * log (A.law t).V⁻¹) = (A.law t).V ^ a := by
    rw [Real.rpow_def_of_pos hp, log_inv, neg_mul_neg, mul_comm]
  rw [he]
  exact ⟨(ht p).trans (by linarith), (ht p).trans
    ((mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (by norm_num)).trans h₂)⟩

/-- Combine the conditional rate with projection stability on the disjoint
union of ordered null pairs. Eventual estimates there hold simultaneously
for every null pair in each sufficiently large row. -/
theorem EndpointRates.nullModerate_of_stability (h : EndpointRates A l)
    (hs : A.ProjectionStability l) (hη : 0 < η) : A.NullModerate l η := by
  intro κ hκ ε hε
  obtain ⟨K, hb⟩ := hs.exception h.toGrowth hη hκ
  let S := Σ t, (A.law t).NullPair
  let f : S → T := fun z ↦ z.1
  let i := fun z : S ↦ z.2.val.1
  let k := fun z : S ↦ z.2.val.2
  have hr := (h.reindex (f := f) tendsto_comap).rate_of_exception (K := K)
    hη hκ i k (eventually_all_rows.mpr hb)
  apply eventually_all_rows.mp
  filter_upwards [hr.1, Metric.tendsto_nhds.mp hr.2 ε hε] with z hp ht
  simp only [Real.dist_eq, sub_neg_eq_add] at ht
  exact ⟨hp, ht⟩

/-- Endpoint equivalence with the only remaining probability input
isolated as the uniform projection stability estimate. -/
theorem EndpointRates.endpoint_of_stability (h : EndpointRates A l)
    (hs : A.ProjectionStability l) (hη : 0 < η) :
    Tendsto (fun t ↦ (A.law t).endpoint η / (A.law t).endpointScale η) l (𝓝 1) :=
  h.toGrowth.endpoint_of_moderate hη (h.nullModerate_of_stability hs hη)

end TMO
