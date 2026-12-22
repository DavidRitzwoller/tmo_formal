/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.MatchingExperiment.MatchingLayers
import Mathlib.Tactic.Linarith

/-!
# Row sums and constant directions of a matching covariance
-/

@[expose] public section
open Matrix Finset
open ELU
namespace TMO

variable {J R I : Type*} [Fintype J] [DecidableEq I] (w : J → ℝ)
  (v : J → Pairing R I) (θ : ℝ)

noncomputable def matchingCov (θ : ℝ) (w : J → ℝ) (v : J → Pairing R I) :=
  layerCov (fun e ↦ matchMatrix e) θ w v

theorem matchMatrix_quadratic_bound [Fintype I] (e : Pairing R I) (z : I → ℝ) :
    |z ⬝ᵥ (matchMatrix e *ᵥ z)| ≤ ∑ i, z i ^ 2 := by
  have he (i : I) : (matchMatrix e *ᵥ z) i = z (pairPartner e i) := matchMatrix_mul e i z
  simp only [dotProduct, he]
  exact pairPartner_bound e z

theorem matchingLayers_row [Fintype I] (i : I) :
    (∑ k, matchingCov θ w v i k) = 1 + θ * ∑ j, w j := by
  simp only [matchingCov, layerCov, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, sum_add_distrib]
  rw [sum_comm (f := fun k j ↦ θ * w j * matchMatrix (v j) i k)]
  simp [← Finset.mul_sum, matchMatrix_row, Matrix.one_apply]

theorem matchingLayers_diag (i : I) : matchingCov θ w v i i = 1 := by
  simp [matchingCov, layerCov, Matrix.sum_apply, matchMatrix_diag]

theorem matchingLayers_nonneg (hθ : 0 ≤ θ) (hw : ∀ j, 0 ≤ w j) (i k : I) :
    0 ≤ matchingCov θ w v i k := by
  rw [matchingCov, layerCov, Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply]
  refine add_nonneg (by split <;> simp) (sum_nonneg fun j _ ↦ ?_)
  rw [Matrix.smul_apply, smul_eq_mul, matchMatrix_apply]
  exact mul_nonneg (mul_nonneg hθ (hw j)) (by split <;> simp)

theorem matchingLayers_sparse [Fintype I] (i : I) :
    #{k | k ≠ i ∧ matchingCov θ w v i k ≠ 0} ≤ Fintype.card J := by
  let f (j : J) := pairPartner (v j) i
  refine (card_le_card (t := univ.image f) ?_).trans (card_image_le.trans_eq card_univ)
  intro k hk
  obtain ⟨_, hki, hne⟩ := mem_filter.mp hk
  by_contra hn
  have h (j : J) : pairPartner (v j) i ≠ k :=
    fun hj ↦ hn (mem_image.mpr ⟨j, mem_univ j, hj⟩)
  exact hne (by simp [matchingCov, layerCov, hki.symm, Matrix.sum_apply,
    matchMatrix_apply, h])

theorem matchingLayers_shift {n : ℕ} (v : J → Pairing R (Fin n)) :
    layerCov residualMatch θ w v =
      matchingCov θ w v - (θ * ∑ j, w j) • meanProjection n := by
  simp only [matchingCov, layerCov, residualMatch, smul_sub, sum_sub_distrib, ← Finset.sum_smul,
    ← Finset.mul_sum, add_sub_assoc]

theorem matchingLayers_size (hθ : 0 ≤ θ) (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1) :
    θ * (∑ j, w j) ∈ Set.Icc (0 : ℝ) (Fintype.card J * θ) := by
  refine ⟨mul_nonneg hθ (sum_nonneg fun j _ ↦ (hw j).1), ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((sum_le_sum (s := univ) fun j _ ↦ (hw j).2).trans_eq
    (by simp)) hθ

theorem matchingCov_lower {n : ℕ} (v : J → Pairing R (Fin n))
    (hθ : 0 ≤ θ) (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1) :
    SpectralLower (matchingCov θ w v) (1 - Fintype.card J * θ) :=
  layerCov_lower (fun e ↦ matchMatrix e) _ _ _ matchMatrix_hermitian
    (fun e ↦ matchMatrix_quadratic_bound e) hθ hw

end TMO
