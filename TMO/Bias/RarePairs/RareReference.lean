/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.Residualization.CorrectionRegime
public import TMO.Bias.RarePairs.GaussianGramReference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reference screening probability for a null spatial pair

Part (i) of `lem: rare null pair screening`. Restrict the comparison
to an event on which the projected parameters are within a constant
times the target variance of the independent law.
-/

@[expose] public section
open MeasureTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η δ : ℝ} (M : Model b n d s)

/-- The reference mass including the positive floor used in the
logarithmic comparison. -/
theorem Model.reference_mass (h : CorrectionRegime M) (hη : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    M.H δ 1 0 + exp (-log M.V⁻¹) ≤ 3 * M.V ^ η * exp 1 := by
  obtain ⟨⟨⟨i,k⟩,hn⟩⟩ := M.nullPair_nonempty
  change M.units.mat i k = 0 at hn
  have he := (M.feasibleH_mean i k δ).trans_le (hδ.2 i k hn)
  refine gaussianGramTail_reference (μ := M.P) (R := M.R i k)
    (a := fun Y ↦ ψ (M.projectedCov (primary Y)) i k)
    (c := fun Y ↦ M.projectedCov (primary Y) i k)
    (D := 2 * (M.D + 2 * M.perturbationSize)) M.θ δ
    (M.feasibleH_integrable i k δ) he ((M.allMoments_R i k).pow 2).integrable
    M.perturbationSize_pos (M.R_second i k) h.log (M.floor_le h.log hη)
    (by linarith [h.radius]) (by
      rw [← mul_assoc (16 : ℝ) 2, show (16 : ℝ) * 2 = 32 by norm_num]
      exact h.transport) ?_
  intro Y hy
  exact (M.null_projected_radius i k hn Y (by linarith [h.radius])).trans (by linarith)

theorem Model.rare_probability (h : CorrectionRegime M) (hη : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    M.H δ 1 0 ≤ (3 * exp 1) * M.V ^ η :=
  (le_add_of_nonneg_right (exp_pos _).le).trans
    ((M.reference_mass h hη hδ).trans_eq (by ring))

theorem Model.rare_beta (h : CorrectionRegime M) (hη : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) :
    |M.β δ| ≤ (24 * exp 1) * M.V ^ η * M.level := by
  have hl : 0 ≤ M.level := zero_le_one.trans (M.level_one h.log)
  exact (gaussianGramTail_scale_rare M.θ δ h.log).trans
    ((mul_le_mul_of_nonneg_left (M.reference_mass h hη hδ)
      (by positivity : 0 ≤ 8 * M.level)).trans_eq (by ring))

/-- Part (ii). Subtract the two Taylor expansions about the same point.
The deterministic radius is retained inside the quadratic term. -/
theorem Model.rare_remainder (h : CorrectionRegime M) (hη : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) (i k : Fin n) (hn : M.units.mat i k = 0)
    (Y : Data n d) (hr : M.R i k Y ≤ 1 / 8) :
    |M.HRemainder i k δ Y| ≤
      16512 * exp 1 * (3 * M.V ^ η * exp 1) * M.level ^ 2 *
        ((M.D ^ 2 + M.R i k Y ^ 2) * exp (32 * M.level * M.R i k Y)) :=
  gaussianGramTail_local_change M.θ δ
    (M.null_projected_radius i k hn Y (by linarith [h.centering]))
    (M.null_oracle_radius h.small i k hn) (M.R_nonneg i k Y)
    (by linarith [h.centering]) h.log h.local_bound (M.reference_mass h hη hδ)

end TMO
