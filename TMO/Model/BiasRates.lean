/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Model.Asymptotics
public import ELU.Analysis.Inequalities.LogSquareBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The asymptotic regime for bias approximation

Retain the single limit in `eq: bias approximation conditions`.
Derive the separate smallness and local projection conditions used in
the proof, including at the two boundary indices.
-/

@[expose] public section
open Filter Real ELU
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)
  {T : Type*} {A : ModelArray b T} {l : Filter T} {η : ℝ}

/-- Projection size in `eq: feasible residualization lemma condition`. -/
noncomputable def Model.localSize : ℝ :=
  M.V * (√(d * log M.V⁻¹) + log M.V⁻¹)

/-- The regime of Lemmas 4.2 and 4.3 and Theorem 4.1. -/
structure BiasRates (A : ModelArray b T) (l : Filter T) (η : ℝ) : Prop extends Growth A l where
  rate : Tendsto (fun t ↦ A.d t * (A.law t).V ^ (1 + η) * log (A.law t).V⁻¹ +
    A.s t * √(A.d t) / A.n t) l (𝓝 0)

/-- The first term tends to zero by eventual nonnegativity of both terms. -/
theorem BiasRates.first (h : BiasRates A l η) :
    Tendsto (fun t ↦ A.d t * (A.law t).V ^ (1 + η) * log (A.law t).V⁻¹)
      l (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ h.rate
  · filter_upwards [h.toGrowth.log_target.eventually (eventually_ge_atTop 0)] with t ht
    have := (A.law t).target_pos
    positivity
  · filter_upwards with t
    exact le_add_of_nonneg_right (by positivity)

/-- The sparsity term vanishes, including the factor from the auxiliary dimension. -/
theorem BiasRates.second (h : BiasRates A l η) :
    Tendsto (fun t ↦ (A.s t : ℝ) * √(A.d t) / A.n t) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h.rate
  filter_upwards [h.toGrowth.log_target.eventually (eventually_ge_atTop 0)] with t ht
  have := (A.law t).target_pos
  exact le_add_of_nonneg_left (by positivity)

/-- The small sparsity fraction used in both decomposition estimates. -/
theorem BiasRates.sparse (h : BiasRates A l η) :
    Tendsto (fun t ↦ (A.s t : ℝ) / A.n t) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h.second
  filter_upwards [h.outcomes.eventually (eventually_ge_atTop 1)] with t ht
  have hd : 1 ≤ √(A.d t) := Real.one_le_sqrt.mpr (by exact_mod_cast ht)
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hd) (by positivity)

/-- The squared local term is dominated by the first bias condition
when the index is at most one. -/
theorem BiasRates.projection (h : BiasRates A l η) (hη : η ≤ 1) :
    Tendsto (fun t ↦ (A.d t : ℝ) * (A.law t).V ^ 2 * log (A.law t).V⁻¹)
      l (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ h.first
  · filter_upwards [h.toGrowth.log_target.eventually (eventually_ge_atTop 0)] with t ht
    positivity
  filter_upwards [h.toGrowth.target_zero.eventually (gt_mem_nhds zero_lt_one),
    h.toGrowth.log_target.eventually (eventually_ge_atTop 0)] with t hv hl
  have he := rpow_le_rpow_of_exponent_ge (A.law t).target_pos hv.le
    (show 1 + η ≤ (2 : ℝ) by linarith)
  rw [rpow_two] at he
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hl

/-- Both terms of the local condition vanish without a restriction
on the ratio of log inverse variance to the auxiliary dimension. -/
theorem BiasRates.local_zero (h : BiasRates A l η) (hη : η ≤ 1) :
    Tendsto (fun t ↦ (A.law t).localSize) l (𝓝 0) := by
  have he := (h.projection hη).sqrt.add h.toGrowth.target_log_zero
  rw [Real.sqrt_zero, add_zero] at he
  apply he.congr'
  filter_upwards with t
  let v := (A.law t).V
  rw [Model.localSize, mul_add, show (A.d t : ℝ) * v ^ 2 * log v⁻¹ =
    v ^ 2 * (A.d t * log v⁻¹) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (A.law t).target_pos.le]

/-- The two cases of `eq: bias logarithmic square absorption` applied
to the target variance. -/
theorem Growth.log_sq_absorption (h : Growth A l) (hη : 0 ≤ η) :
    ∀ᶠ t in l, (A.law t).V ^ (1 + η) * log (A.law t).V⁻¹ ^ 2 ≤
      A.d t * (A.law t).V ^ (1 + η) * log (A.law t).V⁻¹ + 1 / √(A.d t) := by
  have hd : Tendsto (fun t ↦ (A.d t : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.outcomes
  filter_upwards [hd.eventually eventually_rpow_log_sq_le,
    h.target_zero.eventually (gt_mem_nhds zero_lt_one)] with t ht hv
  exact ht (A.law t).target_pos hv.le (le_add_of_nonneg_right hη)

end TMO
