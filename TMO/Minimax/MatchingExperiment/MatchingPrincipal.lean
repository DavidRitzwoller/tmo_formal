/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Matrices.PrincipalDeletion
public import TMO.Minimax.MatchingExperiment.MatchingRowSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Principal restrictions of weighted matching covariances

An embedding may omit any vertices. The sparsity and spectral bounds
hold for arbitrary restrictions. When at most one is omitted, the
total covariance depends only on the weights and the dimensions.
-/

@[expose] public section
open Finset Matrix
open ELU
namespace TMO

variable {J R : Type*} [Fintype J] {N n : ℕ} (f : Fin n ↪ Fin N)
  (θ : ℝ) (w : J → ℝ) (v : J → Pairing R (Fin N))

noncomputable def restrictedMatchingCov := (matchingCov θ w v).submatrix f f

theorem restrictedMatchingCov_diag (i : Fin n) :
    restrictedMatchingCov f θ w v i i = 1 :=
  matchingLayers_diag w v θ _

theorem restrictedMatchingCov_sparse (i : Fin n) :
    #{k | k ≠ i ∧ restrictedMatchingCov f θ w v i k ≠ 0} ≤ Fintype.card J :=
  (principal_sparse_le f (matchingCov θ w v) i).trans (matchingLayers_sparse w v θ _)

theorem restrictedMatchingCov_row (hθ : 0 ≤ θ) (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    ∑ k, |restrictedMatchingCov f θ w v i k| ≤ 1 + Fintype.card J * θ := by
  have hp := matchingLayers_nonneg w v θ hθ (fun j ↦ (hw j).1)
  simp only [restrictedMatchingCov, submatrix_apply, abs_of_nonneg (hp _ _)]
  exact (principal_row_le f hp i).trans ((matchingLayers_row w v θ _).trans_le
    (add_le_add_right (matchingLayers_size w θ hθ hw).2 _))

theorem restrictedMatchingCov_lower (hθ : 0 ≤ θ) (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1) :
    SpectralLower (restrictedMatchingCov f θ w v) (1 - Fintype.card J * θ) :=
  (matchingCov_lower w θ v hθ hw).principal f.injective

theorem restrictedMatchingCov_upper (hθ : 0 ≤ θ) (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1)
    (z : Fin n → ℝ) :
    (∑ i, ∑ k, z i * restrictedMatchingCov f θ w v i k * z k) ≤
      (1 + Fintype.card J * θ) * ∑ i, z i ^ 2 :=
  (le_abs_self _).trans (abs_quadratic_le_of_rows
    (restrictedMatchingCov_lower f θ w v hθ hw).hermitian
    (restrictedMatchingCov_row f θ w v hθ hw) z)

theorem restrictedMatchingCov_total (hn : N ≤ n + 1) :
    (∑ i, ∑ k, restrictedMatchingCov f θ w v i k) =
      (n : ℝ) + (2 * n - N) * θ * ∑ j, w j := by
  have hh := layerCov_hermitian (fun e ↦ matchMatrix e) θ w v matchMatrix_hermitian
  have hc (k : Fin N) : ∑ i, matchingCov θ w v i k = 1 + θ * ∑ j, w j := by
    have hs (i : Fin N) : matchingCov θ w v i k = matchingCov θ w v k i := hh.apply k i
    simp only [hs, matchingLayers_row]
  have ht := principal_total_one_deletion f (by simpa using hn) (matchingLayers_diag w v θ)
    (matchingLayers_row w v θ) hc
  simp only [Fintype.card_fin] at ht
  simp only [restrictedMatchingCov, submatrix_apply, ht]
  ring

end TMO
