/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Comparison.GramCovarianceTaylor
public import TMO.Regret.FeasibleTransfer.SharedGramTransfer
public import TMO.Regret.FeasibleTransfer.FourRows.Rectangles.PairRectangle
import Mathlib.Tactic.FinCases

/-!
# The four Gaussian Gram endpoints as a covariance rectangle
-/

@[expose] public section
open Matrix Real
open ELU
namespace TMO

variable {I : Type*} [Fintype I] {A : Matrix I I ℝ} {d : ℕ}

def pairPositions : Fin 2 ⊕ Fin 2 → Fin 4 :=
  Sum.elim ![0,1] ![2,3]

theorem gramEndpoint_blocks (ha : A.IsHermitian) (P Q : Matrix I I ℝ) (i j k l : I) :
    (gramEndpoint A P Q ![i,j,k,l]).submatrix pairPositions pairPositions =
      pairedCov ((P * A * Pᵀ).submatrix ![i,j] ![i,j]) ((Q * A * Qᵀ).submatrix ![k,l] ![k,l])
        ((P * A * Qᵀ).submatrix ![i,j] ![k,l]) := by
  have h : Q * A * Pᵀ = (P * A * Qᵀ)ᵀ := by
    have ht : Aᵀ = A := by rw [← conjTranspose_eq_transpose_of_trivial]; exact ha
    rw [transpose_mul, transpose_mul, transpose_transpose, ht, Matrix.mul_assoc]
  ext (u|u) (v|v) <;>
    simp only [pairedCov, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, transpose_apply, submatrix_apply, gramEndpoint_apply] <;>
    fin_cases u <;> fin_cases v <;> simp [pairPositions, h]

theorem gramEndpoint_paired (ha : A.PosSemidef) (P Q : Matrix I I ℝ) (i j k l : I)
    (w : Fin d → ℝ) (δ : ℝ) :
    weightedGramCov w δ (gramEndpoint A P Q ![i,j,k,l]) 0 1 2 3 =
      pairedEventCov ((P * A * Pᵀ).submatrix ![i,j] ![i,j]) ((Q * A * Qᵀ).submatrix ![k,l] ![k,l])
        ((P * A * Qᵀ).submatrix ![i,j] ![k,l])
        (weightedGramEvent w δ 0 1) (weightedGramEvent w δ 0 1) := by
  have ht := weightedGramCov_submatrix (gramEndpoint_psd ha P Q ![i,j,k,l]) pairPositions w δ
    (.inl 0) (.inl 1) (.inr 0) (.inr 1)
  rw [gramEndpoint_blocks ha.1] at ht
  exact ht.symm

variable [DecidableEq I]

theorem gramDifference_rectangle (ha : A.PosSemidef) (P : Matrix I I ℝ) (i j k l : I)
    (w : Fin d → ℝ) (δ : ℝ) :
    gramDifference w δ A P ![i,j,k,l] =
      pairRectangle (A.submatrix ![i,j] ![i,j]) (A.submatrix ![k,l] ![k,l])
        ((P * A * Pᵀ).submatrix ![i,j] ![i,j]) ((P * A * Pᵀ).submatrix ![k,l] ![k,l])
        ((P * A * Pᵀ).submatrix ![i,j] ![k,l]) ((P * A).submatrix ![i,j] ![k,l])
        ((A * Pᵀ).submatrix ![i,j] ![k,l]) (A.submatrix ![i,j] ![k,l])
        (weightedGramEvent w δ 0 1) (weightedGramEvent w δ 0 1) := by
  simp only [gramDifference, gramEndpoint_paired ha, transpose_one, Matrix.one_mul, Matrix.mul_one,
    pairRectangle]

end TMO
