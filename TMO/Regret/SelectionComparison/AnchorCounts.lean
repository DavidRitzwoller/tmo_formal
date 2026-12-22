/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.SelectionComparison.AnchorCrossing
public import TMO.Regret.OracleBank.BankBlocks
public import ELU.Statistics.Selection.SparseExceptions
public import ELU.Statistics.Selection.SelectionMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expected counts of selected and changed entries in the population bank
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Matrix Real Finset
open scoped symmDiff
namespace TMO
variable {b : Bounds} {n d s m l : ℕ} {M : Model b n d s} {δ α : ℝ}

theorem Model.anchor_selection (M : Model b n d s) (δ : ℝ) (e : Fin m ↪ Fin (d + 1)) :
    SelectionMatrix (M.blockMask δ e) (M.anchorEvent δ e) :=
  ⟨M.blockMask_choice δ e, M.measurable_anchorEvent δ e,
    fun Y i j ↦ M.blockMask_eq_indicator δ e i j Y⟩

theorem Bounds.crossFirst_nonneg (b : Bounds) (m : ℕ) : 0 ≤ b.crossFirst m := by
  have := b.bankFactor_pos m
  unfold crossFirst bankException
  positivity

theorem Bounds.crossSecond_nonneg (b : Bounds) (m : ℕ) (ha : 0 < α) :
    0 ≤ b.crossSecond m α := by
  unfold crossSecond bankException
  positivity

theorem BankRegime.anchor_count (h : BankRegime M) (F : Fin n → Fin n → Set (Data n d))
    {p K : ℝ} (hp : 0 ≤ p) (hk : 0 ≤ K)
    (hf : ∀ i j, M.units.mat i j = 0 → M.P.real (F i j) ≤ p + K * M.regretRate ^ 2) :
    (∑ i, ∑ j, M.P.real (F i j)) ≤ (n : ℝ) ^ 2 * (p + (K + 2) * M.regretRate ^ 2) := by
  have he := sparse_exception_sum (fun i j ↦ M.units.mat i j) (fun i j ↦ M.P.real (F i j))
    M.sparse (show 0 ≤ p + K * M.regretRate ^ 2 by positivity) zero_le_one hf
    (fun _ _ ↦ measureReal_le_one)
  rw [Fintype.card_fin, mul_one] at he
  have hs := mul_le_mul_of_nonneg_left ((div_le_iff₀ M.n_pos).mp h.support_rate) M.n_pos.le
  linarith only [he,hs]

theorem BankRegime.anchor_selected (h : BankRegime M) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (e : Fin m ↪ Fin (d + 1)) :
    (∑ i, ∑ j, M.P.real (M.anchorEvent δ e i j)) ≤
      (n : ℝ) ^ 2 * (2 * M.H δ 1 0 + (b.crossSecond m (1 / 8) + 2) * M.regretRate ^ 2) := by
  have hp := (M.H_range δ 1 0).1
  refine h.anchor_count _ (by positivity) (b.crossSecond_nonneg m (by norm_num)) ?_
  intro i j h0
  have ht := h.anchor_null hδ e i j h0 (α := 1 / 8) (by norm_num) (by norm_num)
  have hv := (le_abs_self _).trans ((abs_measureReal_sub_le_measureReal_symmDiff
    (M.measurable_anchorEvent δ e i j).nullMeasurableSet
    (M.populationEvent_measurable δ i j).nullMeasurableSet).trans ht)
  rw [M.population_null δ i j h0] at hv
  linarith only [hv]

theorem BankRegime.anchor_pair_uniform (h : BankRegime M) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (e : Fin m ↪ Fin (d + 1)) (f : Fin l ↪ Fin (d + 1)) (i j : Fin n) :
    M.P.real (M.anchorEvent δ e i j ∆ M.anchorEvent δ f i j) ≤
      (b.crossFirst m + b.crossFirst l) * M.regretRate := by
  have hf := h.anchor_uniform hδ f i j
  rw [symmDiff_comm] at hf
  rw [add_mul]
  exact (measureReal_symmDiff_le (t := M.populationEvent δ i j) _).trans
    (add_le_add (h.anchor_uniform hδ e i j) hf)

theorem BankRegime.anchor_changed (h : BankRegime M) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (e : Fin m ↪ Fin (d + 1)) (f : Fin l ↪ Fin (d + 1)) (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    (∑ i, ∑ j, M.P.real (M.anchorEvent δ e i j ∆ M.anchorEvent δ f i j)) ≤
      (n : ℝ) ^ 2 * (16 * α * M.H δ 1 0 +
        (b.crossSecond m α + b.crossSecond l α + 2) * M.regretRate ^ 2) := by
  have hp := (M.H_range δ 1 0).1
  refine h.anchor_count (fun i j ↦ M.anchorEvent δ e i j ∆ M.anchorEvent δ f i j)
    (by positivity) (add_nonneg (b.crossSecond_nonneg m ha) (b.crossSecond_nonneg l ha)) ?_
  intro i j h0
  have hf := h.anchor_null hδ f i j h0 ha ha'
  rw [symmDiff_comm] at hf
  exact (measureReal_symmDiff_le (t := M.populationEvent δ i j) _).trans
    ((add_le_add (h.anchor_null hδ e i j h0 ha ha') hf).trans_eq (by ring))

end TMO
