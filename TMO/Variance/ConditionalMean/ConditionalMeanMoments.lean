/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.Residualization.CorrectionRegime
public import ELU.Probability.Gaussian.Moments.GaussianProductFourth
public import ELU.Analysis.Series.WeightedLocalNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted moments for the conditional mean difference

The primary product is squared. The Cauchy–Schwarz step now uses
fourth moments of the product and moments of all orders of the
maximum entry perturbation.
-/

@[expose] public section
open MeasureTheory ELU Real Filter
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)
  {T : Type*} {A : ModelArray b T} {l : Filter T} {η : ℝ}

/-- Numerical inequalities eventually implied by the single rate
condition. The series now uses the fourth-order shift. -/
structure VarianceRegime : Prop extends CorrectionRegime M where
  gap : M.D ≤ b.c / 8
  squareSeries : 16 * exp 1 * M.perturbationSize * (2 * (32 * M.level)) ≤ 1 / 2
  smallTarget : M.V ≤ 1
  smallProduct : M.V * √d ≤ 1

theorem BiasRates.variance_regime (h : BiasRates A l η) (hη : η ≤ 1) :
    ∀ᶠ t in l, VarianceRegime (A.law t) := by
  have hd := h.toGrowth.target_zero.const_mul (2 * b.C + 1)
  have hs := (h.local_zero hη).const_mul (16 * exp 1 * (3 * b.momentConstant) * (2 * 32))
  have hv := h.second.const_mul b.C
  rw [mul_zero] at hd hs hv
  have hc := b.lower
  filter_upwards [h.correction_regime hη, hd.eventually (gt_mem_nhds (by positivity :
    0 < b.c / 8)), hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    h.toGrowth.target_zero.eventually (gt_mem_nhds zero_lt_one),
    hv.eventually (gt_mem_nhds zero_lt_one)] with t ht h1 h2 h3 h4
  refine ⟨ht,h1.le,?_,h3.le,?_⟩
  · refine le_trans (le_of_eq ?_) h2.le
    rw [Model.localSize_eq]
    unfold Model.perturbationSize
    ring
  · have hn : (A.law t).V ≤ b.C / A.n t := (A.law t).target_bounds.2
    have hp : (1 : ℝ) ≤ A.s t := by exact_mod_cast (A.law t).sparsity_pos
    have := b.upper
    refine le_trans (mul_le_mul_of_nonneg_right hn (sqrt_nonneg _)) (le_trans ?_ h4.le)
    rw [div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sqrt_nonneg _) hp) b.upper.le)
      (by positivity)

/-- `eq: conditional mean target fourth moment`. -/
theorem Model.primary_product_fourth (i k : Fin n) :
    lpNorm (primaryProduct i k) 4 M.P ≤ 4 * b.C ^ 2 :=
  M.primary_vector.product_fourth_norm b.upper.le M.centered_diag_uniform i k

/-- `eq: conditional mean weighted perturbation moments`, including
order zero for the series calculation. -/
theorem Model.squared_weight_R (i k : Fin n) (m : ℕ) :
    (∫ Y, primaryProduct i k Y ^ 2 * M.R i k Y ^ m ∂M.P) ≤
      (4 * b.C ^ 2) ^ 2 * (M.perturbationSize * m) ^ m := by
  by_cases hm : m = 0
  · simp only [hm, pow_zero, mul_one]
    have he := lpNorm_even_pow (M.allMoments_primaryProduct i k).integrable.aestronglyMeasurable
      (by decide : 0 < 1)
    simp only [Nat.cast_one, mul_one] at he
    rw [← he]
    refine pow_le_pow_left₀ lpNorm_nonneg ((M.primary_product_norm i k).trans ?_) _
    exact mul_le_mul_of_nonneg_right (by norm_num [Real.sqrt_le_iff]) (sq_nonneg _)
  have hm' := Nat.pos_of_ne_zero hm
  exact squared_weight_power_le (M.allMoments_primaryProduct i k) (M.allMoments_R i k)
    (M.R_nonneg i k) hm' (M.primary_product_fourth i k) ((M.R_norm i k hm').trans_eq (by
      rw [perturbationSize, mul_right_comm (3 * b.momentConstant) M.V]))

/-- Norm of a weighted power. Use orders one, two, four and five. -/
theorem Model.product_R_norm (i k : Fin n) {q : ℕ} (hq : 0 < q) :
    lpNorm (fun Y ↦ primaryProduct i k Y * M.R i k Y ^ q) 2 M.P ≤
      4 * b.C ^ 2 * (3 * b.momentConstant * (2 * q) * M.V) ^ q := by
  refine lpNorm_weighted_power_le (M.allMoments_primaryProduct i k) (M.allMoments_R i k)
    (M.R_nonneg i k) hq (M.primary_product_fourth i k) ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    M.R_norm i k (m := 2 * q) (by omega)

end TMO
