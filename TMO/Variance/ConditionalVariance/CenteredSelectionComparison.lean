/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.SelectionCovariance
public import TMO.Variance.ConditionalMean.ConditionalMeanMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite block comparison for the centered reference
-/

@[expose] public section
open ELU Matrix Real Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Apply the population lower bound after restricting to distinct rows. -/
theorem Model.pairBlock_lower (i j k l : Fin n) (x : pairRows i j k l → ℝ) :
    b.c * (∑ a, x a ^ 2) ≤
      ∑ a, ∑ t, x a * pairBlock M.units.mat i j k l a t * x t :=
  principal_quadratic_lower M.units.psd.1 M.units.lower Subtype.val_injective x

theorem Model.pairBlock_error (i j k l : Fin n) (a t : pairRows i j k l) :
    |pairBlock M.centeredCov i j k l a t - pairBlock M.units.mat i j k l a t| ≤ M.D :=
  M.centered_error a t

theorem Model.pairBlock_size (i j k l : Fin n) :
    (Fintype.card (pairRows i j k l) : ℝ) * M.D ≤ 4 * M.D := by
  apply mul_le_mul_of_nonneg_right _ M.D_pos.le
  rw [Fintype.card_coe]
  exact_mod_cast pairRows_card i j k l

theorem Model.pairBlock_centered_lower (h : VarianceRegime M) (i j k l : Fin n)
    (x : pairRows i j k l → ℝ) :
    b.c / 2 * (∑ a, x a ^ 2) ≤
      ∑ a, ∑ t, x a * pairBlock M.centeredCov i j k l a t * x t := by
  refine le_trans ?_ (quadratic_lower_perturbation (M.pairBlock_lower i j k l)
    M.D_pos.le (M.pairBlock_error i j k l) x)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [M.pairBlock_size i j k l, h.gap]

/-- Display `eq: centered local gaussian covariance comparison` for any
threshold. One common bound covers all coincidences of indices. -/
theorem Model.centered_Ψ_comparison (h : VarianceRegime M) (δ : ℝ) (i j k l : Fin n) :
    |M.Ψ M.centeredCov δ i j k l - M.Ψ M.units.mat δ i j k l| ≤
      (18 / b.c) * √d * M.D := by
  have hc := b.lower
  have ht : (Fintype.card (pairRows i j k l) : ℝ) * M.D < b.c := by
    linarith only [M.pairBlock_size i j k l, h.gap, hc]
  unfold Ψ weightedGramCov
  refine (centeredArrayLaw_eventCov (M.units.psd.1.submatrix _)
    (M.centered_psd.1.submatrix _) (M.pairBlock_lower i j k l) M.D_pos.le
    (M.pairBlock_error i j k l) ht (measurableSet_weightedGramEvent _ _ _ _)
    (measurableSet_weightedGramEvent _ _ _ _)).trans ?_
  rw [Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_left (M.pairBlock_size i j k l)
    (by positivity : 0 ≤ 9 / (2 * b.c) * √d)).trans_eq (by ring)

end TMO
