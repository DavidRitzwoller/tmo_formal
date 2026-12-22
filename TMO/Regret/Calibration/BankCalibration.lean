/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.Calibration.RegretReduction
public import TMO.Regret.Selector.SampleSeparation
public import TMO.Regret.Calibration.PenaltyCalibration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two sides of fixed multiplier calibration

The anchor error includes the empirical dispersion deficit and the
deviation of the trace from the oracle expectation. The transfer
error centers the change of the primary estimate.
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Filter Real
namespace TMO
variable {b : Bounds} {n d s g : ℕ} (M : Model b n d s)
  {T : Type*} {A : ModelArray b T} {l : Filter T}

noncomputable def Model.bankMean (δ : ℝ) : ℝ := ∫ Y, M.populationEstimate δ Y ∂M.P

/-- Left side in `eq: fixed bank oracle anchor approximation`. -/
noncomputable def Model.anchorError (c δ : ℝ) (Y : Data n d) : ℝ :=
  |M.bankTrace δ Y - sampleMean (M.bankValues δ Y)| +
    √(max 0 (c * M.bankScale δ Y ^ 2 -
      sampleMean (fun i ↦ center (M.bankValues δ Y) i ^ 2))) +
    |M.bankTrace δ Y - M.bankMean δ|

/-- Left side in `eq: fixed bank feasible oracle transfer`. -/
noncomputable def Model.transferError (δ : ℝ) (Y : Data n d) : ℝ :=
  |estimate Y 0 δ - M.populationEstimate δ Y - (M.V + M.bias δ - M.bankMean δ)| +
    |penalty Y δ - M.bankPenalty δ Y|

theorem Model.target_add_bias (δ : ℝ) : M.V + M.bias δ = ∫ Y, estimate Y 0 δ ∂M.P := by
  rw [bias, integral_sub ((M.memLp_estimate 0 δ).integrable one_le_two)
    (integrable_const _), integral_const, probReal_univ, one_smul, add_sub_cancel]

/-- The four estimates used in the proof for one threshold. -/
structure Model.BankCalibration (η δ H K c D : ℝ) (Y : Data n d) : Prop where
  anchor : M.anchorError c δ Y ≤ penaltyGap H c / 2 * M.bankScale δ Y +
    M.V * (K * M.regretRate)
  contrast : |M.populationEstimate δ Y - M.bankMean δ| + M.bankPenalty δ Y ≤
    M.V * (K * (M.V ^ (η / 2) + M.regretRate))
  transfer : M.transferError δ Y ≤ M.V * (K * M.regretRate)
  deviation : √(Var[fun z ↦ estimate z 0 δ; M.P]) ≤
    D * (M.bankScale δ Y + M.V * (K * M.regretRate))

/-- Fixed grid inputs to the score comparison. -/
def ModelArray.BankBounds (A : ModelArray b T) (l : Filter T) (G : Grid g) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ H : ℝ, 0 < H → ∃ K c D : ℝ, 0 < K ∧ 0 < c ∧ 0 ≤ D ∧
    EventBound (fun t ↦ (A.law t).P) l ε fun t Y ↦ ∀ j,
      (A.law t).BankCalibration (G.η j) ((A.law t).thresholdAt G j) H K c D Y

theorem Model.grid_of_bank (G : Grid g) {Y : Data n d} {H K c D : ℝ}
    (hd : 0 < d) (hr : 0 ≤ M.regretRate) (hk : 0 < K) (hc : 0 < c) (hD : 0 ≤ D)
    (hq : ∀ i, b.c / 2 ≤ penaltyWeight Y i ∧ penaltyWeight Y i ≤ 1)
    (ht : ∀ j, |M.populationEstimate (M.thresholdAt G j) Y - M.bankTrace (M.thresholdAt G j) Y| ≤
      H * M.gridScale G Y j)
    (hb : ∀ j, M.BankCalibration (G.η j) (M.thresholdAt G j) H K c D Y) :
    M.GridCalibration G (2 * K) (penaltyGap H c / 2) D Y := by
  have hv := M.target_pos
  have hw (i) : 0 < penaltyWeight Y i ∧ penaltyWeight Y i ≤ 1 :=
    ⟨(half_pos b.lower).trans_le (hq i).1, (hq i).2⟩
  constructor
  · intro j
    let δ := M.thresholdAt G j
    have hu := weightedRMS_coercive hd hw (M.bankValues δ Y) hc (M.bankScale_nonneg δ Y)
      (ht j) (u := M.bankMean δ) (e := M.V * (K * M.regretRate)) (hb j).anchor
    have he := score_lower_transfer (b := estimate Y 0 δ) (v := M.V + M.bias δ)
      (q := penalty Y δ) hu (E := M.V * (K * M.regretRate)) (hb j).transfer
    exact le_trans (by unfold gridScale δ; linarith only) he
  · intro j
    let δ := M.thresholdAt G j
    have he := score_upper_transfer (b := estimate Y 0 δ) (v := M.V + M.bias δ)
      (q := penalty Y δ) (hb j).contrast (E := M.V * (K * M.regretRate)) (hb j).transfer
    exact he.trans (by linarith only [show 0 ≤ M.V * K * M.V ^ (G.η j / 2) by positivity])
  · intro j
    exact (hb j).deviation.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith : K ≤ 2 * K) hr) hv.le)) hD)

/-- One multiplier for the deviations at all true grid endpoints. -/
theorem bankScale_control (A : ModelArray b T) (l : Filter T) (G : Grid g)
    {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ EventBound (fun t ↦ (A.law t).P) l ε fun t Y ↦ ∀ j,
      |(A.law t).populationEstimate ((A.law t).thresholdAt G j) Y -
        (A.law t).bankTrace ((A.law t).thresholdAt G j) Y| ≤ H * (A.law t).gridScale G Y j := by
  let := G.nonzero
  let u := ε / (Fintype.card (Fin g) : ℝ)
  have hu : 0 < u := div_pos he (by exact_mod_cast Fintype.card_pos)
  let H := √(1 / u)
  have hh : 0 < H := sqrt_pos.mpr (by positivity)
  refine ⟨H, hh, eventBound_all (P := fun j t Y ↦
    |(A.law t).populationEstimate ((A.law t).thresholdAt G j) Y -
      (A.law t).bankTrace ((A.law t).thresholdAt G j) Y| ≤ H * (A.law t).gridScale G Y j) ?_⟩
  intro j
  unfold EventBound
  filter_upwards with t
  simp only [not_le]
  refine ((A.law t).bankScale_tail ((A.law t).thresholdAt G j) hh).trans_eq ?_
  rw [show H ^ 2 = 1 / u from sq_sqrt (by positivity), one_div_one_div]

/-- The fixed multiplier argument, conditional on the bank comparisons. -/
theorem RegretRates.calibration_of_bank (h : RegretRates A l) (G : Grid g)
    (hb : A.BankBounds l G) : A.Calibration l G := by
  intro ε he
  obtain ⟨H,hH,ht⟩ := bankScale_control A l G (half_pos (half_pos he))
  obtain ⟨K,c,D,hK,hc,hD,hu⟩ := hb _ (half_pos he) H hH
  refine ⟨2 * K, penaltyGap H c / 2, D, by positivity, half_pos (penaltyGap_pos hc H), hD, ?_⟩
  have hw := h.separation (half_pos (half_pos he))
  refine (hu.both (hw.both ht)).imp ?_
  filter_upwards [h.controls, h.outcomes.eventually (eventually_ge_atTop 1)] with t hr hd Y hY
  exact (A.law t).grid_of_bank G hd hr.2.2.1 hK hc hD hY.2.1 hY.2.2 hY.1

end TMO
