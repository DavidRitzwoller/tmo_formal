/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.UpperBound.MinimaxEndpoint
public import TMO.Shared.Covariance.AuxiliaryScales
public import ELU.Asymptotics.Rates.GaussianMiss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds at the left endpoint in Theorem 4.2(ii)

Use both sides of the endpoint equivalence. Its upper bound controls
miss probabilities. Its lower bound controls the ideal null probability.
-/

@[expose] public section
open Real ELU Filter Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η : ℝ} (M : Model b n d s)

/-- The bounds used in `eq: constrained minimax uniform endpoint scale`,
`eq: constrained diagonal endpoint convergence` and
`eq: constrained ideal null standard deviation bound`. -/
structure MinimaxScale (M : Model b n d s) (η : ℝ) : Prop where
  outcomes : 0 < d
  units : 1 ≤ log n
  lower : 0 ≤ M.endpoint η
  upper : M.endpoint η ≤ 4 * b.C * √(log n) / √d
  diagonal : 2 * M.endpoint η ≤ 1
  null : gaussianTail (M.endpoint η) 0 M.v₀ ≤ M.V ^ (η / 2)

theorem Model.minimax_scale_sq (hd : 0 < d) (hη : 0 < η) (hη' : η ≤ 1)
    (hl : 0 ≤ log M.V⁻¹) (hu : log M.V⁻¹ ≤ 2 * log n)
    (he : 0 ≤ M.endpoint η) (he' : M.endpoint η ≤ 2 * M.endpointScale η) :
    M.endpoint η ^ 2 ≤ 16 * b.C ^ 2 * (log n / d) := by
  have hv := M.v₀_pos hd
  refine (pow_le_pow_left₀ he he' 2).trans ?_
  rw [Model.endpointScale, mul_pow, sq_sqrt (by positivity)]
  calc
    _ ≤ (2 : ℝ) ^ 2 * (2 * 1 * (b.C ^ 2 / d) * (2 * log n)) := by
      have hb := (M.v₀_bounds hd).2
      gcongr
    _ = _ := by ring

variable {T : Type*} {A : ModelArray b T} {l : Filter T}

theorem MinimaxEndpointRates.scale_array (h : MinimaxEndpointRates A.n A.d A.s l)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ i in l, MinimaxScale (A.law i) η := by
  have hr := h.endpointRates (A := A)
  have ht := hr.reparametrization_endpoint hη
  have hn : Tendsto (fun i ↦ (A.n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.units
  have he := (h.moderate.const_mul (16 * b.C ^ 2))
  rw [mul_zero] at he
  filter_upwards [ht.eventually (lt_mem_nhds (by norm_num : (3 : ℝ) / 4 < 1)),
    ht.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    hr.toGrowth.endpointScale_pos hη,
    hr.toGrowth.log_target.eventually (eventually_ge_atTop (16 * log 2 / η)),
    hr.toGrowth.log_target.eventually (eventually_ge_atTop 0),
    hn.eventually (eventually_ge_atTop b.c⁻¹),
    (tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop 1),
    h.outcomes.eventually (eventually_gt_atTop 0),
    he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with i h₁ h₂ hp hv hl hc hn' hd he'
  let M := A.law i
  have hl' : 1 ≤ log (A.n i) := hn'
  have hlo : 3 / 4 * M.endpointScale η ≤ M.endpoint η := ((lt_div_iff₀ hp).mp h₁).le
  have hhi : M.endpoint η ≤ 2 * M.endpointScale η := ((div_lt_iff₀ hp).mp h₂).le
  have h0 : 0 ≤ M.endpoint η := le_trans (by positivity) hlo
  have hw := M.minimax_scale_sq hd hη hη' hl
    (log_inv_le_two_log b.lower hc M.target_bounds.1) h0 hhi
  refine ⟨hd, hl', h0, ?_, ?_, gaussianReal_log_tail M.target_pos (M.v₀_pos hd) hη hv hlo⟩
  · have hub := b.upper
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, mul_pow, mul_pow, sq_sqrt (by linarith : 0 ≤ log (A.n i)),
      sq_sqrt (by positivity)]
    exact hw.trans_eq (by ring)
  · have hx : M.endpoint η ^ 2 < 1 / 4 := hw.trans_lt he'
    nlinarith

theorem MinimaxEndpointRates.scale {u v w : T → ℕ}
    (h : MinimaxEndpointRates u v w l) (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ i in l, ∀ M : Model b (u i) (v i) (w i), MinimaxScale M η :=
  h.uniform (p := fun M ↦ MinimaxScale M η) fun {_} {D} _ hD ↦
    MinimaxEndpointRates.scale_array (A := D) hD hη hη'

end TMO
