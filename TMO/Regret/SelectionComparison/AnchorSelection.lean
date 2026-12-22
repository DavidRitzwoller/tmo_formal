/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.OracleBank.BlockScreen
public import TMO.Regret.SelectionComparison.ScreenPerturbation

/-!
# Selection events in the fixed population bank
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Matrix
open scoped symmDiff
namespace TMO
variable {b : Bounds} {n d s m : ℕ} (M : Model b n d s)

noncomputable def Model.anchorEvent (δ : ℝ) (e : Fin m ↪ Fin (d + 1)) (i k : Fin n) :
    Set (Data n d) :=
  residualSelection M.populationData M.outcomes.mat e δ i k

theorem Model.anchorEvent_eq (δ : ℝ) (e : Fin m ↪ Fin (d + 1)) (i k : Fin n) :
    M.anchorEvent δ e i k =
      {Y | ((d : ℝ) + 1 - m) * δ ≤
        |∑ j, M.anchorResidual e Y j i * M.anchorResidual e Y j k|} := by
  simp only [anchorEvent, residualSelection, rowGram, anchorResidual, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one]

theorem Model.measurable_anchorEvent (δ : ℝ) (e : Fin m ↪ Fin (d + 1)) (i k : Fin n) :
    MeasurableSet (M.anchorEvent δ e i k) := by
  rw [M.anchorEvent_eq]
  have hd : Measurable M.populationData := by unfold populationData; fun_prop
  have hm : Measurable (M.anchorResidual e) :=
    (measurable_blockResidual M.outcomes.mat e).comp hd
  exact measurableSet_le measurable_const
    (show Measurable (fun Y ↦ ∑ j, M.anchorResidual e Y j i * M.anchorResidual e Y j k)
      by fun_prop).norm

theorem Model.blockMask_eq_indicator (δ : ℝ) (e : Fin m ↪ Fin (d + 1)) (i k : Fin n)
    (Y : Data n d) : M.blockMask δ e Y i k = (M.anchorEvent δ e i k).indicator 1 Y := by
  rw [M.anchorEvent_eq, Set.indicator_apply]
  simp only [blockMask, blockIndicator, Matrix.of_apply, Pi.one_apply, Set.mem_ofPred_eq]

theorem Model.anchorEvent_zero (hd : 0 < d) (δ : ℝ) (i k : Fin n) :
    M.anchorEvent δ (singletonBlock 0) i k = M.populationEvent δ i k := by
  rw [M.anchorEvent_eq, populationEvent]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [M.anchorGram_singleton, M.bankResidual_zero, oracleScreen, sampleMean,
    Nat.cast_one, add_sub_cancel_right, abs_div, abs_of_pos hd', le_div_iff₀ hd', mul_comm δ]

/-- The same population row pairs are independent for every regressor
block when the four spatial cross entries vanish. -/
theorem Model.anchor_cov_zero (δ : ℝ) (e : Fin m ↪ Fin (d + 1)) (i j k l : Fin n)
    (hik : M.units.mat i k = 0) (hil : M.units.mat i l = 0)
    (hjk : M.units.mat j k = 0) (hjl : M.units.mat j l = 0) :
    eventCov M.P (M.anchorEvent δ e i j) (M.anchorEvent δ e k l) = 0 := by
  have hg := (M.population_array.block_regression M.outcomes.posDef e).1
  have hi := hg.indep_gram i j k l hik hil hjk hjl
  have ha : MeasurableSet {x : ℝ | ((d : ℝ) + 1 - m) * δ ≤ |x|} :=
    measurableSet_le measurable_const measurable_id.norm
  rw [M.anchorEvent_eq, M.anchorEvent_eq]
  exact eventCov_of_indep hi ha ha

end TMO
