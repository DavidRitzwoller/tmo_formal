/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import TMO.ConditionalScreening
import Mathlib.Tactic.Ring

/-!
# Conditional scales on the projection event

The event constrains the pair scale and the correlation by a common
multiple of V log(1/V). Include the probability-one conditions on the
primary vector for the fixed-vector representation.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Real Filter
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} {T : Type*}

/-- Projection event in `eq: null moderate deviation projection event`,
intersected with the probability-one event of valid regression. -/
def Model.projectionEvent (M : Model b n d s) (K : ℝ) (i k : Fin n) : Set (Fin n → ℝ) :=
  {x | GoodPrimary x ∧
    |ψ (M.projectedCov x) i k - 1| + |ρ (M.projectedCov x) i k| ≤ K * (M.V * log M.V⁻¹)}

/-- Measurability of the fixed-vector covariance entries. -/
theorem Model.measurable_projectedCov (M : Model b n d s) (i k : Fin n) :
    Measurable (fun x ↦ M.projectedCov x i k) := by
  simp only [projectedCov, congruence_apply, projection, Matrix.of_apply, residualWeight]
  fun_prop

/-- The projection event is measurable in the centered primary vector. -/
theorem Model.measurable_projectionEvent (M : Model b n d s) (K : ℝ) (i k : Fin n) :
    MeasurableSet (M.projectionEvent K i k) := by
  have hm := M.measurable_projectedCov
  simp only [projectionEvent, Set.ofPred_and]
  refine measurableSet_goodPrimary.inter ?_
  apply measurableSet_le _ measurable_const
  unfold ρ ψ
  fun_prop

variable {A : ModelArray b T} {l : Filter T} {K : ℝ}

/-- The scale of the allowable perturbation vanishes. -/
theorem Growth.target_log_zero (h : Growth A l) :
    Tendsto (fun t ↦ (A.law t).V * log (A.law t).V⁻¹) l (𝓝 0) := by
  have ht := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h.target_inv
  simpa only [Function.comp_def, id_eq, div_inv_eq_mul, mul_comm] using ht

/-- Rowwise membership in the projection event. -/
def ScreeningRows.Stable (R : ScreeningRows A) (l : Filter T) (K : ℝ) : Prop :=
  ∀ᶠ t in l, R.x t ∈ (A.law t).projectionEvent K (R.i t) (R.k t)

variable {R : ScreeningRows A}

/-- Valid primary vectors on the projection event. -/
theorem ScreeningRows.Stable.good (he : R.Stable l K) :
    ∀ᶠ t in l, GoodPrimary (R.x t) :=
  he.mono fun _ ht ↦ ht.1

/-- Each of the two errors is controlled by the same envelope. -/
theorem ScreeningRows.Stable.errors (he : R.Stable l K) :
    ∀ᶠ t in l, |R.spread t - 1| ≤ K * ((A.law t).V * log (A.law t).V⁻¹) ∧
      |R.corr t| ≤ K * ((A.law t).V * log (A.law t).V⁻¹) := by
  filter_upwards [he] with t ht
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans ht.2,
    (le_add_of_nonneg_left (abs_nonneg _)).trans ht.2⟩

/-- Uniform pair scale convergence on the good event. -/
theorem ScreeningRows.Stable.spread_one (he : R.Stable l K) (h : Growth A l) :
    Tendsto R.spread l (𝓝 1) := by
  have ht := h.target_log_zero.const_mul K
  rw [mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (he.errors.mono fun _ hx ↦ by rw [Real.norm_eq_abs]; exact hx.1) ht

/-- Uniform pair correlation convergence on the good event. -/
theorem ScreeningRows.Stable.corr_zero (he : R.Stable l K) (h : Growth A l) :
    Tendsto R.corr l (𝓝 0) := by
  have ht := h.target_log_zero.const_mul K
  rw [mul_zero] at ht
  exact squeeze_zero_norm' (he.errors.mono fun _ hx ↦ by rw [Real.norm_eq_abs]; exact hx.2) ht

/-- Conditional scale comparison in the proof of the null-pair estimate. -/
theorem ScreeningRows.Stable.scale_limit (he : R.Stable l K) (h : Growth A l) :
    Tendsto (fun t ↦ R.scale t / √(A.law t).v₀) l (𝓝 1) := by
  have ht := ((he.spread_one h).mul ((tendsto_const_nhds (x := 1)).add
    ((he.corr_zero h).pow 2)).sqrt).mul h.auxRatio_one
  norm_num at ht
  refine ht.congr' (Eventually.of_forall fun t ↦ ?_)
  unfold ScreeningRows.scale gramScale Model.auxRatio
  ring

end TMO
