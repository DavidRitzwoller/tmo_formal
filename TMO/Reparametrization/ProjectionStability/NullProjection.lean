/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Reparametrization.ProjectionStability.PrimaryPerturbation
public import TMO.Reparametrization.ProjectionStability.ProjectionStability
public import ELU.Asymptotics.Rates.GaussianLogThreshold

/-!
# Projection stability for every null pair

Control the failure probability before averaging over the independent
secondary residuals. The cutoff depends on the requested power and on
the common conditioning bounds alone.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Filter Real
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {q : ℝ}

/-- Transfer the primary good-event bound to the projected correlation
and scale, discarding only a null set of degenerate primary vectors. -/
theorem Model.projectionFailure_le (hv : M.V ≤ 1 / 2) (hc : (2 * b.C + 1) * M.V ≤ 1)
    (hl : 1 ≤ log M.V⁻¹) (hd : b.entryError (b.cutoff q) * (M.V * log M.V⁻¹) ≤ 1 / 2)
    (hq : 0 < q) {i k : Fin n} (hnull : M.units.mat i k = 0) :
    M.projectionFailure (3 * b.entryError (b.cutoff q)) i k ≤
      exp (-(1 / (32 * b.C)) / M.V) + 8 * M.V ^ (q + 1) := by
  have hx : AEMeasurable (primary (n := n) (d := d)) M.P :=
    (M.centered_array.joint.eval 0).aemeasurable
  refine le_trans ?_ (M.primary_failure hv hc hq i k)
  rw [projectionFailure, measureReal_def, Measure.map_apply_of_aemeasurable hx
    (M.measurable_projectionEvent _ _ _).compl, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [M.ae_goodPrimary] with Y hy
  exact fun hfail hgood ↦ hfail ⟨hy, M.primaryGood_parameters hl hd hnull hgood⟩

/-- The uniform exceptional probability in
`eq: null pair projection stability` is negligible at any fixed power. -/
theorem Growth.projection_stability {T : Type*} {A : ModelArray b T} {l : Filter T}
    (h : Growth A l) : A.ProjectionStability l := by
  intro q hq
  refine ⟨3 * b.entryError (b.cutoff q), mul_pos (by norm_num) (b.entryError_pos _), ?_⟩
  intro ε hε
  have hc := h.target_zero.const_mul (2 * b.C + 1)
  have hd := h.target_log_zero.const_mul (b.entryError (b.cutoff q))
  rw [mul_zero] at hc hd
  have hu := b.upper
  have he := higher_power_exp_bound (fun t ↦ (A.law t).target_pos) h.target_zero
    (by positivity : 0 < 1 / (32 * b.C)) q 8 hε
  filter_upwards [h.target_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hc.eventually (gt_mem_nhds zero_lt_one), h.log_target.eventually (eventually_ge_atTop 1),
    hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), he] with t hv hw hl hr hb p
  exact ((A.law t).projectionFailure_le hv.le hw.le hl hr.le hq p.property).trans hb

end TMO
