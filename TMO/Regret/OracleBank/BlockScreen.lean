/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.OracleBank.BankOracle
public import ELU.Statistics.Selection.IndicatorMatrix
public import ELU.Statistics.Regression.GaussianBlockRegression
import Mathlib.Tactic.Ring

/-!
# Common screens in the fixed bank

The anchor set J in `eq: fixed bank common gaussian representation` is
encoded by an embedding. Its columns remain as zeros in the residual
array, but the normalization is the number of remaining columns.
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Matrix
namespace TMO
variable {b : Bounds} {n d s m : ℕ} (M : Model b n d s)

/-- Centering by the population means of all outcomes. -/
noncomputable def Model.populationData (Y : Data n d) : Data n d :=
  fun j i ↦ Y j i - M.mean j

theorem Model.population_array :
    GaussianArray M.P M.populationData M.units.mat M.outcomes.mat :=
  gaussianArray_sub_mean (X := id) IsGaussian.hasGaussianLaw_id
    (fun j _ ↦ M.mean j) M.mean_eq M.proportional

noncomputable def Model.anchorResidual (e : Fin m ↪ Fin (d + 1)) (Y : Data n d) :=
  blockResidual M.outcomes.mat e (M.populationData Y)

/-- The unnormalized form of the threshold comparison. -/
noncomputable def blockIndicator (m : ℕ) (δ : ℝ) (Z : Data n d) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ if ((d : ℝ) + 1 - m) * δ ≤ |∑ j, Z j i * Z j k| then 1 else 0

theorem blockIndicator_choice (m : ℕ) (δ : ℝ) :
    MatrixChoice (blockIndicator (n := n) (d := d) m δ) := by
  refine matrixChoice_binary (r := 1) ?_ ?_ ?_
  · intro i k
    exact Measurable.ite (measurableSet_le measurable_const
      (show Measurable (fun Z : Data n d ↦ ∑ j, Z j i * Z j k) by fun_prop).norm)
      measurable_const measurable_const
  · intro Z i k
    simp only [blockIndicator, Matrix.of_apply]
    rw [show (∑ j, Z j i * Z j k) = ∑ j, Z j k * Z j i from
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
  · intro Z i k
    simp only [blockIndicator, Matrix.of_apply]
    split <;> simp

/-- The matrix with entries in {0,1} from regressing on an anchor set. -/
noncomputable def Model.blockMask (δ : ℝ) (e : Fin m ↪ Fin (d + 1)) (Y : Data n d) :=
  blockIndicator m δ (M.anchorResidual e Y)

theorem Model.blockMask_choice (δ : ℝ) (e : Fin m ↪ Fin (d + 1)) :
    MatrixChoice (M.blockMask δ e) := by
  have hd : Measurable M.populationData := by unfold populationData; fun_prop
  have ha : Measurable (M.anchorResidual e) :=
    (measurable_blockResidual M.outcomes.mat e).comp hd
  have hb := blockIndicator_choice (n := n) (d := d) m δ
  exact ⟨hb.measurable.comp ha, hb.finite.subset (Set.range_comp_subset_range _ _),
    fun Y ↦ hb.symmetric _⟩

/-- The scale used in the quadratic variance and block replacement estimates. -/
noncomputable def Model.blockWeight (δ : ℝ) (e : Fin m ↪ Fin (d + 1)) (Y : Data n d) :=
  ((n : ℝ) ^ 2)⁻¹ • M.blockMask δ e Y

theorem Model.blockWeight_choice (δ : ℝ) (e : Fin m ↪ Fin (d + 1)) :
    MatrixChoice (M.blockWeight δ e) :=
  (M.blockMask_choice δ e).scale _

theorem Model.anchorGram_singleton (p : Fin (d + 1)) (Y : Data n d) (i k : Fin n) :
    (∑ j, M.anchorResidual (singletonBlock p) Y j i * M.anchorResidual (singletonBlock p) Y j k) =
      ∑ j, M.bankResidual p Y j i * M.bankResidual p Y j k := by
  have hz (i : Fin n) : M.anchorResidual (singletonBlock p) Y p i = 0 :=
    blockResidual_selected M.outcomes.posDef (singletonBlock p) (M.populationData Y) 0 i
  rw [Fin.sum_univ_succAbove _ p, hz, zero_mul, zero_add]
  simp only [anchorResidual, blockResidual_singleton M.outcomes.psd.1 p (M.outcomes.diagonal p)]
  rfl

theorem Model.blockMask_singleton (hd : 0 < d) (δ : ℝ) (p : Fin (d + 1)) (Y : Data n d) :
    M.blockMask δ (singletonBlock p) Y = bankMatrix δ (M.bankResidual p Y) := by
  ext i k
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [blockMask, blockIndicator, Matrix.of_apply, M.anchorGram_singleton,
    bankMatrix, oracleScreen, sampleMean, Nat.cast_one, add_sub_cancel_right,
    abs_div, abs_of_pos hd', le_div_iff₀ hd', mul_comm δ]

theorem Model.blockMask_zero (hd : 0 < d) (δ : ℝ) (Y : Data n d) :
    M.blockMask δ (singletonBlock 0) Y = M.bankScreen δ Y := by
  rw [M.blockMask_singleton hd, M.bankResidual_zero]
  rfl

end TMO
