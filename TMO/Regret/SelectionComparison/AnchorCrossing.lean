/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.SelectionComparison.AnchorSelection
public import TMO.Shared.Covariance.OracleParameters
public import TMO.Regret.SelectionComparison.CrossingWidth
public import TMO.Regret.SelectionComparison.ResidualSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing a bank screen with the primary population screen

Use the common Gaussian array in the proof of
`lem: fixed bank selection matrix comparisons`. Retain the term for
the actual null probability and a quadratic error in the band width.
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Matrix Real
open scoped symmDiff
namespace TMO
variable {b : Bounds} {n d s m : ℕ} {M : Model b n d s} {δ α : ℝ}

theorem BankRegime.anchor_crossing (h : BankRegime M) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (e : Fin m ↪ Fin (d + 1)) (i k : Fin n) (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    M.P.real (M.anchorEvent δ e i k ∆ M.populationEvent δ i k) ≤
      min (4 * (b.bankFactor m * M.regretRate) + 4 * (bankException m * M.V))
        (8 * α * M.P.real (M.populationEvent δ i k) +
          8 * (1 + α⁻¹) * (b.bankFactor m * M.regretRate) ^ 2 + 8 * (bankException m * M.V)) := by
  have hr (hne : i ≠ k) : b.c ≤ 1 - M.units.mat i k ^ 2 := by
    have h0 := M.units.abs_le i k
    have h1 := M.units.abs_le_off hne
    have he := mul_le_of_le_one_right (abs_nonneg (M.units.mat i k)) h0
    rw [← sq, sq_abs] at he
    linarith
  have hF := b.bankFactor_pos m
  have hR := h.rate_nonneg
  have hE : 1 ≤ bankException m := by
    unfold bankException
    linarith [(Nat.cast_nonneg (α := ℝ) m)]
  obtain ⟨hW,hW1,hW2⟩ := b.bankWindow_bounds m
  obtain ⟨hw,hsq⟩ := h.cross_width m
  have he := TMO.GaussianArray.residual_selection_comparison M.population_array
    e (singletonBlock 0) i k
    (M.units.diagonal i) (M.units.diagonal k) (M.units.psd.1.apply i k)
    M.outcomes.posDef M.outcomes.diagonal b.lower b.upper hr M.outcomes.lower M.outcomes.upper
    (fun j ↦ (le_abs_self _).trans (M.outcomes.spectral j))
    (by simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]; positivity)
    hδ h.log ha ha' (q := b.bankFactor m * M.regretRate) (by positivity)
    hW (by simpa using hW1) (by simpa using hW2)
    (E := bankException m) (by simp [bankException]) (by simp [bankException])
    (by
      rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, M.inverse_log_exp]
      exact h.rowTail.trans (le_mul_of_one_le_left M.target_pos.le hE))
    (by simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hw)
    (by simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hsq)
  rw [M.inverse_log_exp] at he
  rw [← M.anchorEvent_zero h.outcomes]
  exact he

noncomputable def Bounds.crossFirst (b : Bounds) (m : ℕ) : ℝ :=
  4 * b.bankFactor m + 4 * bankException m

noncomputable def Bounds.crossSecond (b : Bounds) (m : ℕ) (α : ℝ) : ℝ :=
  8 * (1 + α⁻¹) * b.bankFactor m ^ 2 + 8 * bankException m

theorem BankRegime.anchor_uniform (h : BankRegime M) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (e : Fin m ↪ Fin (d + 1)) (i k : Fin n) :
    M.P.real (M.anchorEvent δ e i k ∆ M.populationEvent δ i k) ≤
      b.crossFirst m * M.regretRate := by
  have ht := (h.anchor_crossing hδ e i k (α := 1 / 4) (by norm_num) le_rfl).trans
    (min_le_left _ _)
  unfold Bounds.crossFirst
  have hv := mul_le_mul_of_nonneg_left h.target_rate
    (show 0 ≤ bankException m by unfold bankException; positivity)
  linarith only [ht,hv]

theorem BankRegime.anchor_null (h : BankRegime M) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (e : Fin m ↪ Fin (d + 1)) (i k : Fin n) (h0 : M.units.mat i k = 0)
    (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    M.P.real (M.anchorEvent δ e i k ∆ M.populationEvent δ i k) ≤
      8 * α * M.H δ 1 0 + b.crossSecond m α * M.regretRate ^ 2 := by
  have ht := (h.anchor_crossing hδ e i k ha ha').trans (min_le_right _ _)
  rw [M.population_null δ i k h0, mul_pow] at ht
  unfold Bounds.crossSecond
  have hv := mul_le_mul_of_nonneg_left h.target_sq
    (show 0 ≤ bankException m by unfold bankException; positivity)
  linarith only [ht,hv]

end TMO
