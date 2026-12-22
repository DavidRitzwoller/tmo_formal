/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.TransferRegime
public import TMO.Regret.FeasibleTransfer.RepeatedIndices.GramSelectionBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Crossing estimates for equal pairs and diagonal entries

Both endpoints use the same population residuals, with or without
the row projection. Multiply the common threshold by the number of
auxiliary outcomes to express each screen as a Gram sum.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset Real ELU
open scoped symmDiff
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {i j : Fin n} {δ : ℝ}

theorem Model.fitEvent_gram (hd : 0 < d) (x : Fin n → ℝ) (δ : ℝ) (i j : Fin n) :
    M.fitEvent x δ i j =
      {Y | δ * d ≤ |rowGram (mixRows (projection x) (M.populationOracle Y)) i j|} := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  ext Y
  simp only [fitEvent, projectedScreen, Set.mem_ofPred_eq, sampleMean, abs_div, abs_of_pos hd',
    le_div_iff₀ hd', rowGram]

theorem Model.populationEvent_gram (hd : 0 < d) (δ : ℝ) (i j : Fin n) :
    M.populationEvent δ i j = {Y | δ * d ≤ |rowGram (M.populationOracle Y) i j|} := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  ext Y
  simp only [populationEvent, oracleScreen, Set.mem_ofPred_eq, sampleMean, abs_div, abs_of_pos hd',
    le_div_iff₀ hd', rowGram]

theorem Model.transfer_diagonal (h : TransferRegime M) (hδ : δ ≤ b.c / 4)
    (i k l : Fin n) (Y : Data n d) :
    |M.changeCov δ i i k l (primary Y)| ≤ 144 * M.loadMax i i k l Y ^ 2 := by
  have hr := M.loadMax_lower i i k l Y
  have ht := h.trace_tail.trans (pow_le_pow_left₀ M.target_pos.le hr 2)
  have hu : δ * d ≤ (∑ j, M.auxCov j j) / 4 := by
    linarith [M.aux_trace_lower, mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) d)]
  have hi : i ∈ pairRows i i k l := by simp [pairRows]
  have := b.lower
  have hh := TMO.GaussianArray.gram_selection_quadratic
    M.population_regression.1 M.aux_posDef.1 b.upper
    (fun j ↦ (M.θ_bounds j).2) (M.units.diagonal i) (M.loadMax_removal hi hi Y)
    ((by positivity : 0 ≤ d * b.c).trans M.aux_trace_lower) ht hu
  refine (M.changeCov_crossing δ i i k l _).trans ?_
  rw [M.fitEvent_gram h.outcomes, M.populationEvent_gram h.outcomes]
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

noncomputable def Model.transferFactor :=
  4 * (2 * gramMultiplier d b.c b.C M.V (log M.V⁻¹) + 5)

theorem Model.transferFactor_nonneg (h : TransferRegime M) : 0 ≤ M.transferFactor := by
  have := zero_le_one.trans h.log
  have := b.upper
  unfold transferFactor gramMultiplier
  positivity

theorem Model.transfer_off (h : TransferRegime M) (hij : i ≠ j) (δ : ℝ) (k l : Fin n)
    (Y : Data n d) :
    |M.changeCov δ i j k l (primary Y)| ≤ M.transferFactor * M.loadMax i j k l Y := by
  have hi : i ∈ pairRows i j k l := by simp [pairRows]
  have hj : j ∈ pairRows i j k l := by simp [pairRows]
  have hn : b.c ≤ 1 - M.units.mat i j ^ 2 := by
    have hs := mul_le_of_le_one_right (abs_nonneg (M.units.mat i j)) (M.units.abs_le i j)
    rw [← sq, sq_abs] at hs
    linarith [M.units.abs_le_off hij]
  have he := h.trace_tail.trans (pow_le_of_le_one M.target_pos.le h.target (by decide))
  have hh := TMO.GaussianArray.gram_selection_linear
    M.population_regression.1 M.units.psd M.aux_posDef b.lower
    b.upper (fun j ↦ (M.θ_bounds j).2) M.aux_lower h.outcomes h.log (M.units.diagonal i)
    (M.units.diagonal j) hn M.target_pos (M.loadMax_lower i j k l Y)
    (M.loadMax_removal hi hi Y) (M.loadMax_removal hi hj Y) (M.loadMax_removal hj hj Y)
    M.aux_trace_lower he M.inverse_log_exp.le (δ * d)
  refine (M.changeCov_crossing δ i j k l _).trans ?_
  rw [M.fitEvent_gram h.outcomes, M.populationEvent_gram h.outcomes, transferFactor, mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

end TMO
