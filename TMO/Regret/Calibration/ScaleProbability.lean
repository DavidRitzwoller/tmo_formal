/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.Calibration.SharedSelection
public import TMO.Regret.Calibration.BankScaleLower
public import TMO.Regret.SelectionComparison.SelectionEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selection counts and the realized oracle scale
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Filter Real
namespace TMO
variable {b : Bounds} {n d s g : ℕ} {M : Model b n d s} {δ ε : ℝ}
  {T : Type*} {A : ModelArray b T} {l : Filter T}

/-- The total number of selected entries and squared row counts control
the projected screen energy, as in `eq: fixed bank screen count concentration`. -/
theorem BankRegime.scale_tail (h : BankRegime M) (he : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hj : ∀ i j k, M.units.mat i j = 0 → M.units.mat i k = 0 → M.units.mat j k = 0 →
      M.P.real (M.populationEvent δ i j ∩ M.populationEvent δ i k) ≤
        M.H δ 1 0 * √(M.H δ 1 0) ∧ √(M.H δ 1 0) ≤ ε / 64) :
    M.P.real {Y | ¬(M.V * √(M.H δ 1 0) ≤ b.scaleFactor * M.bankScale δ Y +
      √(512 / ε) * (M.V * M.regretRate))} ≤ ε := by
  let e := singletonBlock (0 : Fin (d + 1))
  have hz (i j) (h0 : M.units.mat i j = 0) : M.P.real (M.anchorEvent δ e i j) = M.H δ 1 0 := by
    rw [M.anchorEvent_zero h.outcomes, M.population_H, h0]
  have hs := (div_le_iff₀ M.n_pos).mp h.support_rate
  have ht := TMO.SelectionMatrix.energy_tail (M.anchor_selection δ e) (by have := M.three_le; omega)
    M.units.posDef b.lower M.units.lower M.units.mat M.sparse (M.H_range δ 1 0) hz
    (M.anchor_cov_zero δ e) he (K := 0) le_rfl (sq_nonneg M.regretRate) (by linarith) (by
      intro i j k hij hik hjk
      rw [M.anchorEvent_zero h.outcomes, M.anchorEvent_zero h.outcomes, zero_mul, add_zero]
      obtain ⟨u,v⟩ := hj i j k hij hik hjk
      exact u.trans ((mul_le_mul_of_nonneg_left v (M.H_range δ 1 0).1).trans_eq (by ring)))
  rw [mul_zero, add_zero] at ht
  have hε := he.1
  exact le_trans (measureReal_mono fun Y hY ↦
    mt (h.scale_dichotomy Y (by positivity : 0 ≤ 512 / ε)) hY) ht

/-- Confidence affects the coefficient of the rate term only. The
coefficient of the realized scale is fixed before selecting ε. -/
theorem RegretRates.scale_probability (h : RegretRates A l) (G : Grid g) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ EventBound (fun t ↦ (A.law t).P) l ε fun t Y ↦ ∀ j,
      let M := A.law t
      let δ := M.thresholdAt G j
      M.V * √(M.H δ 1 0) ≤ b.scaleFactor * M.bankScale δ Y + K * (M.V * M.regretRate) := by
  let := G.nonzero
  let u := min (ε / Fintype.card (Fin g)) 1
  have hp : (0 : ℝ) < Fintype.card (Fin g) := by exact_mod_cast Fintype.card_pos
  have hu : 0 < u := lt_min (div_pos he hp) zero_lt_one
  refine ⟨√(512 / u), by positivity, eventBound_all ?_⟩
  intro j
  apply EventBound.weaken (he := show u ≤ ε / Fintype.card (Fin g) from min_le_left _ _)
  unfold EventBound
  filter_upwards [h.bankRegime, h.shared_selection G (show 0 < u / 64 by positivity)]
    with t hb hj
  exact hb.scale_tail ⟨hu, min_le_right _ _⟩ (hj j)

end TMO
