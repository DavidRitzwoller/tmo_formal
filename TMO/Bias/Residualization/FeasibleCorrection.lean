/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.Decomposition.BiasComponents
public import TMO.Bias.Residualization.SparseSelection
public import TMO.Bias.RarePairs.NullAggregate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed feasible residualization correction

Combine the scale, sparse and null bounds before taking the uniform
bound over the threshold set.
-/

@[expose] public section
open ELU Real Filter
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η B : ℝ} (M : Model b n d s)

noncomputable def Bounds.correctionConstant (b : Bounds) (B : ℝ) : ℝ :=
  32 * b.nullScaleConstant + 8 * b.C * b.strongConstant B + b.sparseConstant +
    2 * (b.nullInner + b.nullOuter)

theorem Bounds.correctionConstant_nonneg (b : Bounds) (hb : 0 ≤ B) :
    0 ≤ b.correctionConstant B := by
  have := b.nullScaleConstant_nonneg
  have := b.upper
  have := b.strongConstant_nonneg hb
  have := b.sparseConstant_nonneg
  have := b.nullInner_nonneg
  have := b.nullOuter_nonneg
  unfold correctionConstant
  positivity

/-- The signed bound of `lem: feasible residualization aggregates`. -/
theorem Model.feasible_bound (hB : BerryEsseen.{0} B) (hb : 0 ≤ B) (h : CorrectionRegime M)
    (h0 : 0 ≤ η) (h1 : η ≤ 1) : M.FeasibleCorrection η (b.correctionConstant B) := by
  intro δ hδ
  let x := M.V / √d
  let y := (s : ℝ) / n * M.V * √d
  let z := M.V ^ (2 + η) * (d * log M.V⁻¹ + log M.V⁻¹ ^ 2)
  have hv := M.target_pos
  have hl := zero_le_one.trans h.log
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hz : 0 ≤ z := by unfold z; positivity
  have hX : x ≤ x + y + z := by linarith
  have hY : y ≤ x + y + z := by linarith
  have hZ : z ≤ x + y + z := by linarith
  have hK : 0 ≤ 8 * b.C * b.strongConstant B := by
    have := b.upper
    have := b.strongConstant_nonneg hb
    positivity
  rw [M.feasible_decomposition]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add (M.scale_contribution h.outcomes h.small δ)
    (M.sparse_selection hB hb h δ)) (M.null_selection h h0 h1 hδ)).trans ?_
  unfold Bounds.correctionConstant
  conv_rhs => rw [add_mul, add_mul, add_mul, add_assoc (_ * b.nullScaleConstant * _)]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hY
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) b.nullScaleConstant_nonneg))
    (add_le_add (mul_le_mul_of_nonneg_left hX hK)
      (mul_le_mul_of_nonneg_left hY b.sparseConstant_nonneg)))
    (mul_le_mul_of_nonneg_left hZ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (add_nonneg b.nullInner_nonneg b.nullOuter_nonneg)))

/-- Part (ii) of `lem: decomposition approximation`. One constant works
for all laws satisfying the finite size inequalities. -/
theorem Bounds.feasible_correction (b : Bounds) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {n d s : ℕ} (M : Model b n d s), CorrectionRegime M →
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 → M.FeasibleCorrection η H := by
  obtain ⟨B,hb,hB⟩ := berryEsseen.{0}
  exact ⟨b.correctionConstant B, b.correctionConstant_nonneg hb.le,
    fun M h _ h0 h1 ↦ M.feasible_bound hB hb.le h h0 h1⟩

end TMO
