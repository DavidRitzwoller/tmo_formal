/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.Clipping.BlockPerturbationMoments
public import ELU.Algebra.FiniteSums.SharedPairSum
import Mathlib.Tactic.Ring

/-!
# The four contributions to the signed covariance perturbation
-/

@[expose] public section
open MeasureTheory ELU
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Unclipped minus clipped screening covariance. -/
noncomputable def Model.clippingChange (δ : ℝ) (i j k l : Fin n) (Y : Data n d) : ℝ :=
  M.Ψ (M.projectedCov (primary Y)) δ i j k l - M.Ψ (M.clippedCov Y) δ i j k l

/-- Clipped minus centered screening covariance. -/
noncomputable def Model.clippedChange (δ : ℝ) (i j k l : Fin n) (Y : Data n d) : ℝ :=
  M.Ψ (M.clippedCov Y) δ i j k l - M.Ψ M.centeredCov δ i j k l

theorem Model.integrable_clippedChange (h : VarianceRegime M) (δ : ℝ) (i j k l : Fin n) :
    Integrable (fun Y ↦ primaryFourth i j k l Y * M.clippedChange δ i j k l Y) M.P := by
  have ht : AllMoments M.P (M.clippedChange δ i j k l) :=
    (allMoments_const 1).of_abs_le
      (((M.measurable_clipped_Ψ h δ i j k l).sub measurable_const).aestronglyMeasurable)
      (.of_forall fun Y ↦ M.abs_Ψ_sub _ _ δ i j k l)
  exact ((M.primaryFourth_moments i j k l).mul ht).integrable

theorem Model.integrable_clippingChange (h : VarianceRegime M) (δ : ℝ) (i j k l : Fin n) :
    Integrable (fun Y ↦ primaryFourth i j k l Y * M.clippingChange δ i j k l Y) M.P := by
  have ht := (M.integrable_weighted_change δ i j k l).sub
    (M.integrable_clippedChange h δ i j k l)
  refine ht.congr (.of_forall fun Y ↦ ?_)
  simp only [Pi.sub_apply, selectionChange, clippedChange, clippingChange, ← mul_sub,
    sub_sub_sub_cancel_right]

noncomputable def Model.clippedTerm (δ : ℝ) (i j k l : Fin n) : ℝ :=
  ∫ Y, primaryFourth i j k l Y * M.clippedChange δ i j k l Y ∂M.P

/-- At least one of the two pairs has nonzero spatial covariance. -/
def Model.supportedPair (i j k l : Fin n) : Prop :=
  M.units.mat i j ≠ 0 ∨ M.units.mat k l ≠ 0

noncomputable def Model.classOne (δ : ℝ) : ℝ :=
  quadAverage fun i j k l ↦ ∫ Y, primaryFourth i j k l Y * M.clippingChange δ i j k l Y ∂M.P

noncomputable def Model.classTwo (δ : ℝ) : ℝ :=
  quadPart (fun i j k l ↦ ¬fourDistinct i j k l) (M.clippedTerm δ)

noncomputable def Model.classThree (δ : ℝ) : ℝ :=
  quadPart (fun i j k l ↦ fourDistinct i j k l ∧ M.supportedPair i j k l) (M.clippedTerm δ)

noncomputable def Model.classFour (δ : ℝ) : ℝ :=
  quadPart (fun i j k l ↦ fourDistinct i j k l ∧ ¬M.supportedPair i j k l) (M.clippedTerm δ)

/-- Display `eq: centered covariance exact four class decomposition`. -/
theorem Model.covariance_classes (h : VarianceRegime M) (δ : ℝ) :
    M.projectedContribution δ =
      M.classOne δ + M.classTwo δ + M.classThree δ + M.classFour δ := by
  have he (i j k l : Fin n) :
      (∫ Y, primaryFourth i j k l Y * M.selectionChange δ i j k l Y ∂M.P) =
      (∫ Y, primaryFourth i j k l Y * M.clippingChange δ i j k l Y ∂M.P) +
        M.clippedTerm δ i j k l := by
    rw [clippedTerm, ← integral_add (M.integrable_clippingChange h δ i j k l)
      (M.integrable_clippedChange h δ i j k l)]
    refine integral_congr_ae (.of_forall fun Y ↦ ?_)
    simp only [selectionChange, clippingChange, clippedChange, ← mul_add, sub_add_sub_cancel]
  have hp := quadPart_compl fourDistinct (M.clippedTerm δ)
  rw [quadPart_split fourDistinct M.supportedPair] at hp
  rw [classTwo, classThree, classFour, add_assoc, add_assoc, add_comm (quadPart _ _), hp,
    classOne, ← quadAverage_add]
  simp only [projectedContribution, quadAverage, Fintype.card_fin, he]

end TMO
