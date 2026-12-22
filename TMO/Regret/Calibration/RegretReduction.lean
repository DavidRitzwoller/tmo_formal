/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.OracleBank.BankOracle
public import TMO.Regret.Grid.GridBias
public import ELU.Statistics.Selection.CalibratedRegret
import Mathlib.Tactic.Linarith

/-!
# Reduction of the two regret bounds to score and variance comparisons

The selection rule uses actual estimates. Only the analysis of the
rule uses the conditional scale of the oracle. The deterministic
comparison is performed on one event for the entire grid.
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Filter Real
namespace TMO
variable {b : Bounds} {n d s g : ℕ} (M : Model b n d s)
  {T : Type*} {A : ModelArray b T} {l : Filter T}

noncomputable def Model.gridScale (G : Grid g) (Y : Data n d) (j : Fin g) : ℝ :=
  M.bankScale (M.thresholdAt G j) Y

/-- Joint inequalities from the fixed multiplier and risk calibration steps. -/
structure Model.GridCalibration (G : Grid g) (K c D : ℝ) (Y : Data n d) : Prop where
  selected : ∀ j, c * M.gridScale G Y j - M.V * (K * M.regretRate) ≤
    M.V + M.gridBias G j - M.score G Y j
  optimizer : ∀ j, M.V + M.gridBias G j - M.score G Y j ≤
    M.V * (K * (M.V ^ (G.η j / 2) + M.regretRate))
  deviation : ∀ j, √(Var[fun z ↦ estimate z 0 (M.thresholdAt G j); M.P]) ≤
    D * (M.gridScale G Y j + M.V * (K * M.regretRate))

/-- Open input to the conditional reduction. The constants are allowed
to depend on the confidence level, and cover every grid index. -/
def ModelArray.Calibration (A : ModelArray b T) (l : Filter T) (G : Grid g) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K c D : ℝ, 0 < K ∧ 0 < c ∧ 0 ≤ D ∧
    EventBound (fun t ↦ (A.law t).P) l ε fun t Y ↦ (A.law t).GridCalibration G K c D Y

theorem Model.regretBound_ge (G : Grid g) : M.regretRate ≤ M.regretBound G :=
  le_add_of_nonneg_left (rpow_nonneg M.target_pos.le _)

theorem Model.gridCalibration_apply (G : Grid g) {Y : Data n d} {K c D B : ℝ}
    (hk : 0 < K) (hd : 0 ≤ D) (hb : 0 ≤ B) (hr : 0 ≤ M.regretRate)
    (hp : ∀ j, max 0 (M.gridBias G j) ≤ M.V * (B * M.regretRate))
    (h : M.GridCalibration G K c D Y) :
    letI := G.nonzero
    ScoreCalibration M.V (M.regretBound G) (K+B) c D
      (M.gridBias G) (M.score G Y) (M.gridScale G Y) (M.gridRisk G) := by
  let := G.nonzero
  have hv := M.target_pos.le
  have hl := M.regretBound_ge G
  have hm : M.V * (K * M.regretRate) ≤ M.V * ((K+B) * M.regretBound G) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul (le_add_of_nonneg_right hb) hl hr (by positivity)) hv
  refine ⟨fun j ↦ ?_, fun j ↦ M.bankScale_nonneg _ _, fun j ↦ ?_, ?_,
    fun j ↦ (M.gridRisk_bounds G j).1, fun j ↦ ?_⟩
  · exact (le_max_right _ _).trans ((hp j).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (le_add_of_nonneg_left hk.le) hl hr (by positivity)) hv))
  · exact (sub_le_sub le_rfl hm).trans (h.selected j)
  · exact (h.optimizer (M.biasOracle G)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (hr.trans hl)) hv)
  · exact (M.gridRisk_bounds G j).2.trans (add_le_add le_rfl ((h.deviation j).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) hd)))

/-- Both conclusions of Theorem 5.1, conditional on calibration. -/
theorem regret_of_calibration (h : RegretRates A l) (G : Grid g)
    (hc : A.Calibration l G) :
    IsBigOp (fun t ↦ (A.law t).P) l (fun t Y ↦
      (|(A.law t).gridBias G ((A.law t).selector G Y)| -
        |(A.law t).gridBias G ((A.law t).biasOracle G)|) / (A.law t).V)
      (fun t ↦ (A.law t).regretBound G) ∧
    IsBigOp (fun t ↦ (A.law t).P) l (fun t Y ↦
      (A.law t).gridRisk G ((A.law t).selector G Y) -
        (A.law t).gridRisk G ((A.law t).riskOracle G))
      (fun t ↦ (A.law t).regretBound G) := by
  let := G.nonzero
  obtain ⟨B,hB,hp⟩ := h.positive_bias G
  refine calibrated_regret_order (μ := fun t ↦ (A.law t).P)
    (u := fun t ↦ (A.law t).V) (r := fun t ↦ (A.law t).regretBound G)
    (b := fun t ↦ (A.law t).gridBias G) (score := fun t ↦ (A.law t).score G)
    (σ := fun t ↦ (A.law t).gridScale G) (loss := fun t ↦ (A.law t).gridRisk G)
    (fun t ↦ (A.law t).target_pos) ?_ ?_
  · filter_upwards [h.controls] with t ht
    exact ht.2.2.1.trans ((A.law t).regretBound_ge G)
  · intro ε he
    obtain ⟨K,c,D,hk,hl,hd,hu⟩ := hc ε he
    refine ⟨K+B, c, D, by positivity, hl, hd, hu.imp ?_⟩
    filter_upwards [h.controls, hp] with t ht hv Y hy
    exact (A.law t).gridCalibration_apply G hk hd hB ht.2.2.1 hv hy

end TMO
