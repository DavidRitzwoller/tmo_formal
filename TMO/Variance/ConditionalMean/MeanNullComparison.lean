/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalMean.ConditionalMeanTerms
public import TMO.Variance.ConditionalMean.ConditionalMeanMoments
public import TMO.Bias.RarePairs.RareReference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Null-pair conditional means relative to population screening
-/

@[expose] public section
open MeasureTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η δ : ℝ} (M : Model b n d s)

/-- Constant in the square root of the weighted exponential estimate. -/
noncomputable def Bounds.squareExp (b : Bounds) : ℝ :=
  √(4 * ((2 * b.C + 1) ^ 4 * (4 * b.C ^ 2) ^ 2 +
    256 * exp 4 * (4 * b.C ^ 2) ^ 2 * (3 * b.momentConstant) ^ 4))

theorem Bounds.squareExp_nonneg (b : Bounds) : 0 ≤ b.squareExp := sqrt_nonneg _

noncomputable def Model.rawEnvelope (i j : Fin n) (Y : Data n d) : ℝ :=
  (M.D ^ 2 + M.R i j Y ^ 2) * exp (32 * M.level * M.R i j Y)

theorem Model.rawEnvelope_nonneg (i j : Fin n) (Y : Data n d) :
    0 ≤ M.rawEnvelope i j Y := by unfold rawEnvelope; positivity

/-- `eq: conditional mean squared exponential moment` in norm form. -/
theorem Model.raw_envelope_norm (h : VarianceRegime M) (i j : Fin n) :
    MemLp (fun Y ↦ primaryProduct i j Y * M.rawEnvelope i j Y) 2 M.P ∧
    lpNorm (fun Y ↦ primaryProduct i j Y * M.rawEnvelope i j Y) 2 M.P ≤
      b.squareExp * M.V ^ 2 := by
  have hl := zero_le_one.trans (M.level_one h.log)
  obtain ⟨hi,he⟩ := weighted_exponential_norm (M.allMoments_primaryProduct i j)
    (M.allMoments_R i j) (M.R_nonneg i j) (sq_nonneg (4 * b.C ^ 2)) M.perturbationSize_pos.le
    (by positivity : 0 ≤ 32 * M.level) h.squareSeries M.D (M.squared_weight_R i j)
  refine ⟨hi,he.trans_eq ?_⟩
  rw [Bounds.squareExp, ← Real.sqrt_sq (sq_nonneg M.V), ← Real.sqrt_mul (by positivity)]
  unfold D perturbationSize
  congr 1
  ring

/-- `eq: conditional mean raw null expansion`. -/
theorem Model.raw_remainder_local (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) (i j : Fin n) (hn : M.units.mat i j = 0)
    (Y : Data n d) (hr : M.R i j Y ≤ 1 / 8) :
    |M.rawRemainder i j δ Y| ≤
      16512 * exp 1 * (3 * M.V ^ η * exp 1) * M.level ^ 2 * M.rawEnvelope i j Y := by
  have hd := M.D_pos
  have ht := gaussianGramTail_local_change M.θ δ
    (M.null_projected_radius i j hn Y (by linarith [h.centering]))
    (by simp [hd.le] : |(1 : ℝ) - 1| + |(0 : ℝ)| ≤ 2 * M.D)
    (M.R_nonneg i j Y) (by linarith [h.centering]) h.log h.toCorrectionRegime.local_bound
    (M.reference_mass h.toCorrectionRegime h1 hδ)
  rw [rawRemainder, populationChange, hn]
  rw [zero_div] at ht
  exact ht

theorem Model.raw_scale_outside (h : VarianceRegime M) (i j : Fin n)
    (Y : Data n d) (hr : 1 / 8 < M.R i j Y) : |M.rawScale i j Y| ≤ 17 * M.R i j Y := by
  have hu := M.projected_scale_upper h.toCorrectionRegime.small i j Y
  have hl : 0 ≤ ψ (M.projectedCov (primary Y)) i j := sqrt_nonneg _
  unfold rawScale
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `eq: conditional mean raw null complement envelope`. -/
theorem Model.raw_remainder_outside (h : VarianceRegime M) (i j : Fin n) (δ : ℝ)
    (Y : Data n d) (hr : 1 / 8 < M.R i j Y) :
    |M.rawRemainder i j δ Y| ≤ 1 + 544 * √d * M.R i j Y := by
  unfold rawRemainder
  refine (abs_sub _ _).trans (add_le_add (M.abs_populationChange i j δ Y) ?_)
  rw [abs_mul]
  exact (mul_le_mul (M.beta_bound h.outcomes δ) (M.raw_scale_outside h i j Y hr)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

end TMO
