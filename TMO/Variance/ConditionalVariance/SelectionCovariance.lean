/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalMean.ConditionalProducts
public import TMO.Bias.Residualization.ScaleRemainder
public import ELU.Probability.Gaussian.Comparison.GaussianBlockComparison

/-!
# Selection covariance on the distinct rows of two pairs

Display `eq: generic product screening covariance` requires positivity
only on this set of rows. The same Gaussian array generates both events.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Matrix Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- The set T of distinct indices in the ordered pairs. -/
def pairRows (i j k l : Fin n) : Finset (Fin n) := {i, j, k, l}

theorem pairRows_card (i j k l : Fin n) : (pairRows i j k l).card ≤ 4 := by
  unfold pairRows
  have h := card_insert_le i ({j, k, l} : Finset (Fin n))
  have ht := card_insert_le j ({k, l} : Finset (Fin n))
  have hu := card_insert_le k ({l} : Finset (Fin n))
  rw [card_singleton] at hu
  omega

/-- A principal block with one row for each element of T. -/
abbrev pairBlock (K : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :=
  K.submatrix (fun a : pairRows i j k l ↦ a.val) (fun a : pairRows i j k l ↦ a.val)

/-- Covariance of the two weighted Gram selection indicators. -/
noncomputable def Model.Ψ (K : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (i j k l : Fin n) : ℝ :=
  weightedGramCov M.θ δ (pairBlock K i j k l)
    ⟨i, by simp [pairRows]⟩ ⟨j, by simp [pairRows]⟩
    ⟨k, by simp [pairRows]⟩ ⟨l, by simp [pairRows]⟩

theorem Model.abs_Ψ (K : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (i j k l : Fin n) :
    |M.Ψ K δ i j k l| ≤ 1 :=
  abs_weightedGramCov_le_one _ _ _ _ _ _ _

/-- Evaluate both events using any simultaneous representation. -/
theorem Model.Ψ_representation {K : Matrix (Fin n) (Fin n) ℝ} (hp : K.PosSemidef)
    {G : Data n d → Fin d → Fin n → ℝ} (hg : GaussianArray M.P G K 1)
    (S : Data n d → Fin n → Fin n → ℝ)
    (he : ∀ Y i k, S Y i k = (∑ j, M.θ j * (G Y j i * G Y j k)) / d)
    (δ : ℝ) (i j k l : Fin n) :
    M.Ψ K δ i j k l = eventCov M.P {Y | δ ≤ |S Y i j|} {Y | δ ≤ |S Y k l|} := by
  let f (a : pairRows i j k l) := a.val
  rw [Ψ, (hg.restrictRows f).weightedGramCov_eq (hp.submatrix f)]
  simp only [weightedGramEvent, Set.preimage_ofPred_eq, he, Fintype.card_fin, f]

theorem Model.population_Ψ (δ : ℝ) (i j k l : Fin n) :
    M.Ψ M.units.mat δ i j k l = M.populationDependence δ i j k l := by
  obtain ⟨G,hg,-,he⟩ := M.population_regression.1.weighted_gram M.aux_posDef
  exact M.Ψ_representation M.units.psd hg (fun Y ↦ oracleScreen (M.populationOracle Y))
    (fun Y a b ↦ congrArg (fun t : ℝ ↦ t / d) (he Y a b)) δ i j k l

theorem Model.centered_Ψ (δ : ℝ) (i j k l : Fin n) :
    M.Ψ M.centeredCov δ i j k l = eventCov M.P
      {Y | δ ≤ |oracleScreen (M.oracle Y) i j|} {Y | δ ≤ |oracleScreen (M.oracle Y) k l|} := by
  obtain ⟨G,hg,-,he⟩ := M.oracle_representation
  exact M.Ψ_representation M.centered_psd hg (fun Y ↦ oracleScreen (M.oracle Y)) he δ i j k l

theorem Model.projected_Ψ (x : Fin n → ℝ) (δ : ℝ) (i j k l : Fin n) :
    M.Ψ (M.projectedCov x) δ i j k l = eventCov M.P
      {Y | δ ≤ |projectedScreen x (M.oracle Y) i j|}
      {Y | δ ≤ |projectedScreen x (M.oracle Y) k l|} := by
  obtain ⟨G,hg,-,he⟩ := M.projected_representation x
  exact M.Ψ_representation (M.projected_psd x) hg
    (fun Y ↦ projectedScreen x (M.oracle Y)) he δ i j k l

end TMO
