/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.SupportedPairs.SupportedCrossWeight
public import TMO.Variance.ConditionalVariance.ConditionalVarianceRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summation over the third covariance class
-/

@[expose] public section
open ELU Real Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

theorem Model.pair_level_one (h : VarianceRegime M) : quadraticLevel (d * 2) 1 ≤ 3 * √d := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.outcomes
  have ht : (1 : ℝ) ≤ √d := Real.one_le_sqrt.mpr hd
  have hu : √((d : ℝ) * 2) ≤ 2 * √d := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by positivity)]
    linarith
  simp only [quadraticLevel, Nat.cast_mul, Nat.cast_ofNat, mul_one]
  linarith only [hu,ht]

noncomputable def Bounds.supportCross (b : Bounds) : ℝ :=
  (8 * b.crossFactor * (3 * b.C + 1) + 12 * b.marginFactor * b.C ^ 3) * b.blockFirst +
    8 * b.crossFactor * b.blockSecond

theorem Bounds.supportCross_nonneg (b : Bounds) : 0 ≤ b.supportCross := by
  have := b.upper
  have := b.marginFactor_nonneg
  have := b.crossFactor_nonneg
  have := b.blockFirst_nonneg
  have := b.blockSecond_nonneg
  unfold supportCross
  positivity

theorem Model.supportWeight_sum (h : VarianceRegime M) :
    (∑ i, ∑ k, M.supportWeight i k) ≤
      (n : ℝ) ^ 2 * (b.supportCross * M.V ^ 2 * √d) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.outcomes
  have ht : (1 : ℝ) ≤ √d := Real.one_le_sqrt.mpr hd
  have := b.upper
  have := b.marginFactor_nonneg
  have := b.crossFactor_nonneg
  have := b.blockFirst_nonneg
  have := b.blockSecond_nonneg
  refine (sum_le_sum fun i _ ↦ M.supportWeight_row i).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hu := mul_le_mul_of_nonneg_left (M.pair_level_one h)
    (show 0 ≤ b.marginFactor * 4 * b.C ^ 3 * b.blockFirst * M.V ^ 2 by positivity)
  have hv := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (8 * b.crossFactor * (3 * b.C + 1) * b.blockFirst +
      8 * b.crossFactor * b.blockSecond) * M.V ^ 2 by positivity)
  unfold Bounds.supportCross
  linarith only [hu,hv]

/-- The bound holds simultaneously for all thresholds, as in
`eq: feasible covariance third aggregate`. -/
theorem Model.classThree_bound (h : VarianceRegime M) (δ : ℝ) :
    |M.classThree δ| ≤ 36 * b.supportCross * M.V ^ 2 * (s * √d / n) := by
  have hn : 0 < n := by have := M.three_le; omega
  let : NeZero n := ⟨hn.ne'⟩
  have hs := M.supportWeight_sum h
  have hs' : (∑ i, ∑ k, M.supportWeight i k) ≤
      (Fintype.card (Fin n) : ℝ) ^ 2 * (b.supportCross * M.V ^ 2 * √d) := by simpa using hs
  unfold classThree
  refine (quadPart_excluded_rate (a := fun i j ↦ M.units.mat i j) M.sparse
    (fun i j ↦ M.units.psd.1.apply j i) M.sparsity_pos M.supportWeight_nonneg hs'
    ?_ (fun _ _ _ _ hd ↦ M.clippedTerm_cross h hd.1 δ)).trans_eq ?_
  · rintro i j k l ⟨_,hij|hkl⟩ ⟨_,hi,hk⟩
    · exact hij hi
    · exact hkl hk
  · rw [Fintype.card_fin]
    ring

theorem Model.classThree_rate (h : VarianceRegime M) (δ η : ℝ) :
    |M.classThree δ| ≤ 36 * b.supportCross * M.V ^ 2 * M.conditionalRate η := by
  have := b.supportCross_nonneg
  exact (M.classThree_bound h δ).trans (mul_le_mul_of_nonneg_left (M.rate_ge_sparse h η)
    (by positivity))

end TMO
