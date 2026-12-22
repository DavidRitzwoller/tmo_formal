/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalMass
public import ELU.Probability.Gaussian.GramMatrices.Comparison.GramCovarianceTaylor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The block on the ordered rows i, j, k

For the three-row part of the repeated-index sum, both pairs use the
first row. The map from these positions to the original labels also
makes sense when labels repeat.
-/

@[expose] public section
open ELU Real Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Row labels in the order of the two pairs (i,j) and (i,k). -/
def tripleLabels (i j k : Fin n) : Fin 3 → pairRows i j i k :=
  ![⟨i, by simp [pairRows]⟩, ⟨j, by simp [pairRows]⟩, ⟨k, by simp [pairRows]⟩]

abbrev tripleBlock (A : Matrix (Fin n) (Fin n) ℝ) (i j k : Fin n) :=
  (pairBlock A i j i k).submatrix (tripleLabels i j k) (tripleLabels i j k)

theorem Model.Ψ_triple (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (i j k : Fin n)
    (ha : (pairBlock A i j i k).PosSemidef) :
    M.Ψ A δ i j i k = weightedGramCov M.θ δ (tripleBlock A i j k) 0 1 0 2 :=
  (weightedGramCov_submatrix ha (tripleLabels i j k) M.θ δ 0 1 0 2).symm

theorem Model.null_triple_identity (i j k : Fin n)
    (hij : M.units.mat i j = 0) (hik : M.units.mat i k = 0) (hjk : M.units.mat j k = 0) :
    tripleBlock M.units.mat i j k = 1 := by
  have hs (u v) : M.units.mat v u = M.units.mat u v := M.units.psd.isHermitian.apply u v
  ext a u
  fin_cases a <;> fin_cases u <;>
    simp [tripleBlock, pairBlock, tripleLabels, M.units.diagonal, hij, hik, hjk,
      hs i j, hs i k, hs j k]

theorem Model.null_triple_near (i j k : Fin n) (Y : Data n d)
    (hn : tripleBlock M.units.mat i j k = 1) (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ a u : pairRows i j i k,
      |A a u - M.centeredCov a u| ≤ M.blockDelta i j i k Y) (a u : Fin 3) :
    |tripleBlock A i j k a u - (1 : Matrix (Fin 3) (Fin 3) ℝ) a u| ≤
      M.D + M.blockDelta i j i k Y := by
  rw [← hn, add_comm]
  let f := tripleLabels i j k
  exact (abs_sub_le _ (M.centeredCov (f a) (f u)) _).trans
    (add_le_add (ha (f a) (f u)) (M.centered_error (f a) (f u)))

theorem Model.triple_radius (h : VarianceRegime M) (i j k : Fin n) (Y : Data n d) :
    (Fintype.card (Fin 3) : ℝ) * (M.D + M.blockDelta i j i k Y) ≤ 3 / 4 := by
  have hx := (M.blockDelta_le i j i k Y).trans (min_le_right (b.c / 64) (1 / 128))
  rw [Fintype.card_fin, Nat.cast_ofNat]
  linarith only [hx,h.centering]

theorem Model.block_floor (h : VarianceRegime M) {η : ℝ} (h1 : η ≤ 1)
    (i j k l : Fin n) (Y : Data n d) :
    exp (-log M.V⁻¹) ≤
      3 * exp 1 ^ 2 * M.V ^ η * exp (32 * M.level * M.blockDelta i j k l Y) := by
  have hv := M.target_pos
  have he : 1 ≤ 3 * exp 1 ^ 2 := by nlinarith [Real.add_one_le_exp 1]
  exact (M.floor_le h.log h1).trans ((le_mul_of_one_le_left (by positivity) he).trans
    (le_mul_of_one_le_right (by positivity) (M.block_exp_one h i j k l Y)))

end TMO
