/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.RepeatedIndices.TransferCoefficient
public import TMO.Shared.PairSums.EqualPairBound
public import TMO.Shared.PairSums.SparseTriple
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equal off-diagonal pairs and diagonal entries

Apply the first two bounds in the fixed-bank covariance argument
after aggregation. For the regret rate the uniform part of the
Gaussian band bound suffices. The factor involving the square root
of the target is absorbed by the product of the first two rate terms.
-/

@[expose] public section
open ELU Real Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {δ : ℝ}

noncomputable def Bounds.transferEqual (b : Bounds) :=
  2 * b.transferConstant * b.loadMoment 1 / b.c ^ 2

noncomputable def Bounds.transferDiagonal (b : Bounds) :=
  2 * 144 * b.loadMoment 2 / b.c

theorem Bounds.transferEqual_nonneg (b : Bounds) : 0 ≤ b.transferEqual := by
  have := b.loadMoment_nonneg 1
  have := b.transferConstant_pos
  unfold transferEqual
  positivity

theorem Bounds.transferDiagonal_nonneg (b : Bounds) : 0 ≤ b.transferDiagonal := by
  have := b.loadMoment_nonneg 2
  have := b.lower
  unfold transferDiagonal
  positivity

theorem Model.transfer_equal_bound (h : TransferRegime M) (δ : ℝ) :
    |quadPart sameOffPair (M.changeMean δ)| ≤
      b.transferEqual * (M.V * M.regretRate) ^ 2 := by
  let K := b.transferConstant * b.loadMoment 1 * M.regretRate ^ 2
  have he (i j : Fin n) (hij : i ≠ j) : |M.changeMean δ i j i j| ≤ K := by
    have he := M.changeMean_power δ i j i j 1 (M.transferFactor_nonneg h)
      (by simpa only [pow_one] using M.transfer_off h hij δ i j)
    rw [pow_one] at he
    exact he.trans (by
      unfold K
      linarith only [mul_le_mul_of_nonneg_right (M.transfer_factor_rate h) (b.loadMoment_nonneg 1)])
  have hk : 0 ≤ K := mul_nonneg (mul_nonneg b.transferConstant_pos.le
    (b.loadMoment_nonneg 1)) (sq_nonneg _)
  have ht := quadPart_sameOffPair_bound (fun _ _ : Fin n ↦ (0 : ℝ)) (M.changeMean δ)
    (s := 0) (by simp) hk hk (M.changeMean_right δ)
    (fun i j hij ↦ he i j hij) (fun i j hij _ ↦ he i j hij)
  rw [Fintype.card_fin, Nat.cast_zero, zero_mul, zero_add] at ht
  have hn := M.n_pos
  have hc := b.lower
  refine ht.trans ?_
  calc
    _ = 2 * (1 / (n : ℝ)) ^ 2 * K := by field_simp
    _ ≤ 2 * (M.V / b.c) ^ 2 * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) M.inv_n_target 2) (by norm_num)) hk
    _ = _ := by unfold Bounds.transferEqual K; ring

theorem Model.transfer_diagonal_bound (h : TransferRegime M) (hd : δ ≤ b.c / 4) :
    |quadPart (fun i j k l ↦ i = j ∨ k = l) (M.changeMean δ)| ≤
      b.transferDiagonal * (M.V * M.regretRate) ^ 2 := by
  let K := 144 * (b.loadMoment 2 * M.V ^ 2)
  have hk : 0 ≤ K := by have := b.loadMoment_nonneg 2; unfold K; positivity
  have he (i k l : Fin n) : |M.changeMean δ i i k l| ≤ K :=
    M.changeMean_power δ i i k l 2 (by norm_num) (M.transfer_diagonal h hd i k l)
  have ht := quadPart_diagonal_le (M.changeMean δ) (M.changeMean_swap δ)
  have hs := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun k _ ↦
    sum_le_sum (s := univ) fun l _ ↦ he i k l
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [Fintype.card_fin] at ht
  have hn := M.n_pos
  have hc := b.lower
  refine ht.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)).trans ?_)
  calc
    _ = 2 * (1 / (n : ℝ)) * K := by field_simp
    _ ≤ 2 * (M.regretRate ^ 2 / b.c) * K := by
      have hb := M.inv_n_target.trans (div_le_div_of_nonneg_right h.target_sq hc.le)
      gcongr
    _ = _ := by unfold K Bounds.transferDiagonal; ring

end TMO
