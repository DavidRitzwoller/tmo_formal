/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalMean.MeanScaleCancellation
public import TMO.Variance.ConditionalMean.MeanSupportBound
public import TMO.Variance.ConditionalMean.MeanNullBound
public import TMO.Bias.Decomposition.BiasComponents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bound for the second component of the variance approximation
-/

@[expose] public section
open MeasureTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η δ B : ℝ} (M : Model b n d s)

noncomputable def Bounds.meanConstant (b : Bounds) (B : ℝ) : ℝ :=
  (32 * b.rawSecond * b.C + 64 * b.rawFirst) +
    (b.strongConstant B / b.c + 128 / b.c * b.rawFirst + 36 * b.rawFirst / b.c * b.C) +
      2 * b.meanNullConstant

theorem Bounds.meanConstant_nonneg (b : Bounds) (hb : 0 ≤ B) :
    0 ≤ b.meanConstant B := by
  have := b.rawFirst_nonneg
  have := b.rawSecond_nonneg
  have := b.lower
  have := b.upper
  have := b.strongConstant_nonneg hb
  have := b.meanNullConstant_nonneg
  unfold meanConstant
  positivity

/-- The conclusion following the three conditional mean estimates.
Absorb the target times the square root of the dimension as in the
last paragraph of the proof of part (ii). -/
theorem Model.mean_bound (hB : BerryEsseen.{0} B) (hb : 0 ≤ B)
    (h : VarianceRegime M) (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η) :
    lpNorm (M.feasibleMean δ - M.populationMean δ) 2 M.P ≤
      b.meanConstant B * M.V *
        (1 / √d + s * √d / n + M.V ^ (1 + η) * (d * log M.V⁻¹ + log M.V⁻¹ ^ 2)) := by
  let x := M.V / √d
  let y := M.V * (s * √d / n)
  let z := M.V ^ (2 + η) * (d * log M.V⁻¹ + log M.V⁻¹ ^ 2)
  have hv := M.target_pos
  have hl := zero_le_one.trans h.log
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hz : 0 ≤ z := by unfold z; positivity
  have hX : x ≤ x + y + z := by linarith
  have hY : y ≤ x + y + z := by linarith
  have hZ : z ≤ x + y + z := by linarith
  have hc := b.lower
  have hC := b.upper
  have hW : M.V ^ 2 * √d ≤ b.C * (x + y + z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hY hC.le)
    exact (show M.V ^ 2 * √d = M.V * (M.V * √d) by ring).trans_le
      ((mul_le_mul_of_nonneg_left M.target_mul_sqrt_le hv.le).trans_eq (by unfold y; ring))
  have := b.rawFirst_nonneg
  have := b.rawSecond_nonneg
  have := b.strongConstant_nonneg hb
  have := b.meanNullConstant_nonneg
  have he : M.V * (1 / √d + s * √d / n +
      M.V ^ (1 + η) * (d * log M.V⁻¹ + log M.V⁻¹ ^ 2)) = x + y + z := by
    unfold x y z
    rw [show (2 : ℝ) + η = 1 + (1 + η) by ring, Real.rpow_add hv 1 (1 + η),
      Real.rpow_one]
    ring
  rw [mul_assoc, he, Bounds.meanConstant]
  refine (M.mean_triangle δ).trans ((add_le_add (add_le_add (M.mean_scale_norm h.outcomes δ)
    (M.mean_support_norm hB hb h δ)) (M.mean_remainder_norm h h1 hδ)).trans ?_)
  conv_rhs => simp only [add_mul, mul_assoc (32 * b.rawSecond), mul_assoc (36 * b.rawFirst / b.c)]
  exact add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 32 * b.rawSecond))
      (mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 64 * b.rawFirst)))
    (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ b.strongConstant B / b.c))
      (mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 128 / b.c * b.rawFirst)))
      (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 36 * b.rawFirst / b.c))))
    (mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 2 * b.meanNullConstant))

/-- Part (ii) of `lem: variance approximation components`. -/
theorem Bounds.conditional_mean_bound (b : Bounds) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d s : ℕ} (M : Model b n d s), VarianceRegime M →
      ∀ {η δ : ℝ}, η ≤ 1 → δ ∈ M.thresholds η →
        lpNorm (M.feasibleMean δ - M.populationMean δ) 2 M.P ≤
          C * M.V * (1 / √d + s * √d / n +
            M.V ^ (1 + η) * (d * log M.V⁻¹ + log M.V⁻¹ ^ 2)) := by
  obtain ⟨B,hb,hB⟩ := berryEsseen.{0}
  exact ⟨b.meanConstant B, b.meanConstant_nonneg hb.le,
    fun M h _ _ h1 hδ ↦ M.mean_bound hB hb.le h h1 hδ⟩

end TMO
