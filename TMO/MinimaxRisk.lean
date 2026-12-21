/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module


public import TMO.Risk
public import ELU.Probability.TwoPriorRisk
import Mathlib.Tactic.FunProp

/-!
# The minimax problem in Section 4

Use the full observed array, including the primary outcome. The
estimator is any measurable function of this array. The extended
nonnegative integral allows infinite worst-case second moments.
-/

@[expose] public section
open ELU MeasureTheory Real Finset
open scoped ENNReal
namespace TMO

variable {b : Bounds} {n d s : ℕ}

/-- Definition `defn: minimax risks` for one estimator and law. -/
noncomputable def Model.relativeRisk (M : Model b n d s) (T : Data n d → ℝ) : ℝ≥0∞ :=
  relativeRMSE M.P T M.V

/-- The class consists of all laws satisfying the common bounds. -/
noncomputable def minimaxRisk (b : Bounds) (n d s : ℕ) : ℝ≥0∞ :=
  minimaxRMSE (fun M : Model b n d s ↦ M.P) (fun M ↦ M.V)

theorem minimaxRisk_eq (b : Bounds) (n d s : ℕ) :
    minimaxRisk b n d s = ⨅ T : {t : Data n d → ℝ // Measurable t},
      ⨆ M : Model b n d s, M.relativeRisk T.val := rfl

theorem measurable_estimate (j : Fin (d + 1)) (δ : ℝ) :
    Measurable (fun Y : Data n d ↦ estimate Y j δ) := by
  apply Measurable.div_const
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_
  apply Measurable.ite (measurable_selected j i k δ) _ measurable_const
  unfold center sampleMean
  fun_prop

/-- For a fixed threshold, this risk agrees with the one in Theorem 4.1. -/
theorem Model.relativeRisk_estimate (M : Model b n d s) (δ : ℝ) :
    M.relativeRisk (fun Y ↦ estimate Y 0 δ) = ENNReal.ofReal (M.risk δ) := by
  apply relativeRMSE_eq M.target_pos
  have ht := (M.memLp_estimate 0 δ).sub (memLp_const M.V)
  exact (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mp ht

/-- The minimax value is finite without restrictions on candidate estimators. -/
theorem minimaxRisk_le_one (b : Bounds) (n d s : ℕ) : minimaxRisk b n d s ≤ 1 := by
  rw [minimaxRisk_eq]
  refine iInf_le_of_le ⟨fun _ ↦ 0, measurable_const⟩ (iSup_le fun M ↦ ?_)
  change relativeRMSE M.P (fun _ ↦ 0) M.V ≤ 1
  rw [relativeRMSE_eq M.target_pos (integrable_const _), integral_const, probReal_univ,
    one_smul, zero_sub, neg_sq, Real.sqrt_sq M.target_pos.le, div_self M.target_pos.ne',
    ENNReal.ofReal_one]

/-- Any parameterization by admissible laws gives a lower bound for the
full class. In particular the means may be nuisance coordinates. -/
theorem minimax_subfamily {Θ : Type*} (M : Θ → Model b n d s) :
    minimaxRMSE (fun θ ↦ (M θ).P) (fun θ ↦ (M θ).V) ≤ minimaxRisk b n d s :=
  minimaxRMSE_mono (fun m : Model b n d s ↦ m.P) (fun m ↦ m.V) M

end TMO
