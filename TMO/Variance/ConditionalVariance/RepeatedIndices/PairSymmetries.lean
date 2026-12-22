/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.CovarianceClasses
public import ELU.Probability.Gaussian.GramMatrices.GramBlockMarginals

/-!
# Permutations of the two ordered pairs
-/

@[expose] public section
open MeasureTheory ELU Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Use any presentation of the set of distinct indices. -/
theorem Model.Ψ_on (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (i j k l : Fin n)
    (T : Finset (Fin n)) (he : T = pairRows i j k l)
    (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T) (hl : l ∈ T) :
    M.Ψ A δ i j k l =
      weightedGramCov M.θ δ (A.submatrix (fun a : T ↦ a.val) (fun a : T ↦ a.val))
        ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩ := by
  subst T
  rfl

theorem Model.Ψ_left (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (i j k l : Fin n) :
    M.Ψ A δ i j k l = M.Ψ A δ j i k l := by
  have ht : pairRows i j k l = pairRows j i k l := by
    ext; simp only [pairRows, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [M.Ψ_on A δ j i k l _ ht (by simp [pairRows]) (by simp [pairRows])
    (by simp [pairRows]) (by simp [pairRows])]
  exact weightedGramCov_left _ _ _ _ _ _ _

theorem Model.Ψ_right (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (i j k l : Fin n) :
    M.Ψ A δ i j k l = M.Ψ A δ i j l k := by
  have ht : pairRows i j k l = pairRows i j l k := by
    ext; simp only [pairRows, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [M.Ψ_on A δ i j l k _ ht (by simp [pairRows]) (by simp [pairRows])
    (by simp [pairRows]) (by simp [pairRows])]
  exact weightedGramCov_right _ _ _ _ _ _ _

theorem Model.Ψ_comm (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (i j k l : Fin n) :
    M.Ψ A δ i j k l = M.Ψ A δ k l i j := by
  have ht : pairRows i j k l = pairRows k l i j := by
    ext; simp only [pairRows, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [M.Ψ_on A δ k l i j _ ht (by simp [pairRows]) (by simp [pairRows])
    (by simp [pairRows]) (by simp [pairRows])]
  exact weightedGramCov_comm _ _ _ _ _ _ _

theorem Model.clippedTerm_left (δ : ℝ) (i j k l : Fin n) :
    M.clippedTerm δ i j k l = M.clippedTerm δ j i k l := by
  unfold clippedTerm
  refine integral_congr_ae (.of_forall fun Y ↦ ?_)
  dsimp only [primaryFourth, primaryProduct, clippedChange]
  rw [M.Ψ_left (M.clippedCov Y) _ i j k l,
     M.Ψ_left M.centeredCov _ i j k l, mul_comm (primary Y i) (primary Y j)]

theorem Model.clippedTerm_right (δ : ℝ) (i j k l : Fin n) :
    M.clippedTerm δ i j k l = M.clippedTerm δ i j l k := by
  unfold clippedTerm
  refine integral_congr_ae (.of_forall fun Y ↦ ?_)
  dsimp only [primaryFourth, primaryProduct, clippedChange]
  rw [M.Ψ_right (M.clippedCov Y) _ i j k l, M.Ψ_right M.centeredCov _ i j k l,
    mul_comm (primary Y k) (primary Y l)]

theorem Model.clippedTerm_comm (δ : ℝ) (i j k l : Fin n) :
    M.clippedTerm δ i j k l = M.clippedTerm δ k l i j := by
  unfold clippedTerm
  refine integral_congr_ae (.of_forall fun Y ↦ ?_)
  dsimp only [primaryFourth, clippedChange]
  rw [M.Ψ_comm (M.clippedCov Y) _ i j k l, M.Ψ_comm M.centeredCov _ i j k l,
    mul_comm (primaryProduct i j Y) (primaryProduct k l Y)]

/-- The three classes in `eq: repeated index exact three contribution decomposition`. -/
theorem Model.classTwo_decomposition (δ : ℝ) :
    M.classTwo δ =
      quadPart (fun i j k l ↦ i = j ∨ k = l) (M.clippedTerm δ) +
        quadPart sameOffPair (M.clippedTerm δ) + quadPart threeRows (M.clippedTerm δ) :=
  quadPart_repeated _

theorem Model.threeRows_eq (δ : ℝ) :
    quadPart threeRows (M.clippedTerm δ) =
      (4 * ∑ i, ∑ j, ∑ l, if i ≠ j ∧ i ≠ l ∧ j ≠ l then M.clippedTerm δ i j i l else 0) /
        (n : ℝ) ^ 4 := by
  rw [quadPart_threeRows _ (M.clippedTerm_left δ) (M.clippedTerm_right δ), Fintype.card_fin]

end TMO
