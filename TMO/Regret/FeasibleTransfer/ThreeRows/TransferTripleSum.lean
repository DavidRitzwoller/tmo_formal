/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.TransferCorrection
public import ELU.Algebra.FiniteSums.SharedPairSum
import Mathlib.Tactic.Ring

/-!
# Summing the shared-row expansion in the fixed-bank variance
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Finset Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {χ δ : ℝ}

theorem Model.transferCorrection_error (h : TransferRegime M) (i j k : Fin n)
    (he : ∀ Y : Data n d,
      |M.changeCov δ i j i k (primary Y) - M.removed i i Y * χ| ≤
        M.transferTripleFactor δ *
          (tripleMass M.units.mat i j k * M.loadMax i j i k Y + M.loadMax i j i k Y ^ 2)) :
    |M.changeMean δ i j i k - M.transferCorrection χ i j k| ≤
      tripleMass M.units.mat i j k * (M.transferTripleFactor δ * (b.loadMoment 1 * M.V)) +
        M.transferTripleFactor δ * (b.loadMoment 2 * M.V ^ 2) := by
  let q := tripleMass M.units.mat i j k
  let K := M.transferTripleFactor δ
  have hq : 0 ≤ q := tripleMass_nonneg _ _ _ _
  have hK : 0 ≤ K := M.transferTripleFactor_nonneg h δ
  have hw := (M.primaryFourth_moments i j i k).abs
  have hr := M.loadMax_moments i j i k
  have h1 := (hw.mul hr).integrable.const_mul (q * K)
  have h2 := (hw.mul (hr.pow 2)).integrable.const_mul K
  rw [changeMean, transferCorrection, ← integral_sub (M.changeProduct_integrable δ i j i k)
    (M.correction_integrable χ i j k)]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (h1.add h2) ?_).trans ?_)
  · filter_upwards with Y
    dsimp only [changeProduct, Pi.add_apply]
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left (he Y) (abs_nonneg _)).trans_eq ?_
    unfold q K
    ring
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
  have hu := M.weighted_loadMax i j i k 1
  simp only [pow_one] at hu
  exact add_le_add ((mul_le_mul_of_nonneg_left hu (mul_nonneg hq hK)).trans_eq (mul_assoc _ _ _))
    (mul_le_mul_of_nonneg_left (M.weighted_loadMax i j i k 2) hK)

theorem Model.transfer_three_sum (h : TransferRegime M) (hd : 128 ≤ d) (δ : ℝ) :
    |quadPart threeRows (M.changeMean δ)| ≤
      4 * (3 * (n : ℝ) ^ 2 * b.C ^ 2 * (M.transferTripleFactor δ * (b.loadMoment 1 * M.V)) +
        (n : ℝ) ^ 3 * (M.transferTripleFactor δ * (b.loadMoment 2 * M.V ^ 2))) /
        (n : ℝ) ^ 4 := by
  obtain ⟨χ,hχ,he⟩ := M.shared_expansion h hd δ
  have hf := M.transferTripleFactor_nonneg h δ
  have h1 := b.loadMoment_nonneg 1
  have h2 := b.loadMoment_nonneg 2
  have hv := M.target_pos
  have hh := weighted_triple_cancellation M.units.mat (fun i j k ↦ M.changeMean δ i j i k)
    (M.transferCorrection χ) M.row_total M.units.diagonal
    (P := M.transferTripleFactor δ * (b.loadMoment 1 * M.V))
    (Q := M.transferTripleFactor δ * (b.loadMoment 2 * M.V ^ 2))
    (by positivity) (by positivity) (M.transferCorrection_bound h hχ)
    (M.transferCorrection_cancel χ)
    (fun i j k hij _ _ ↦ M.transferCorrection_error h i j k (he i j k hij))
  rw [Fintype.card_fin] at hh
  rw [quadPart_threeRows _ (M.changeMean_left δ) (M.changeMean_right δ), Fintype.card_fin,
    abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 4)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (by positivity)

end TMO
