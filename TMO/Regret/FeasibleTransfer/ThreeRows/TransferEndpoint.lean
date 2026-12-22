/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.RepeatedIndices.TransferRepeated
public import TMO.Regret.FeasibleTransfer.ThreeRows.SharedTriple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The four covariances in the fixed-bank comparison

Use the two choices of row transformation in
`eq: gaussian endpoint covariance matrices`. In the case of three rows
the repeated row enters in the first and third positions.
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Matrix Finset Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

theorem Model.changeCov_endpoint (δ : ℝ) (i j k l : Fin n) (x : Fin n → ℝ) :
    M.changeCov δ i j k l x =
      gramDifference M.θ δ M.units.mat (projection x) ![i,j,k,l] :=
  TMO.GaussianArray.gramEndpoint_difference M.population_regression.1 M.units.psd M.aux_posDef
    (projection x) ![i,j,k,l] δ

theorem Model.loadMax_gramRemoval (i j k l : Fin n) (Y : Data n d) :
    GramRemoval M.units.mat (projection (primary Y)) ![i,j,k,l] (M.loadMax i j k l Y) := by
  have hm (a : Fin 4) : ![i,j,k,l] a ∈ pairRows i j k l := by
    fin_cases a <;> simp [pairRows]
  exact fun a u ↦ M.loadMax_removal (hm a) (hm u) Y

/-- Covariance of two removed components for fixed primary residuals. -/
noncomputable def Model.removed (i k : Fin n) (Y : Data n d) :=
  removalCov M.units.mat (projection (primary Y)) i k

theorem Model.abs_removed {i j k l a u : Fin n} (ha : a ∈ pairRows i j k l)
    (hu : u ∈ pairRows i j k l) (Y : Data n d) :
    |M.removed a u Y| ≤ M.loadMax i j k l Y := (M.loadMax_removal ha hu Y).both

noncomputable def Model.transferTripleFactor (δ : ℝ) :=
  96 * (M.transferFactor + sharedCost b.c b.C d δ)

theorem Model.transferTripleFactor_lower (h : TransferRegime M) (δ : ℝ) :
    sharedCost b.c b.C d δ ≤ M.transferTripleFactor δ := by
  unfold transferTripleFactor
  linarith only [M.transferFactor_nonneg h, sharedCost_nonneg b.c b.C d δ]

theorem Model.transferTripleFactor_nonneg (h : TransferRegime M) (δ : ℝ) :
    0 ≤ M.transferTripleFactor δ :=
  (sharedCost_nonneg _ _ _ _).trans (M.transferTripleFactor_lower h δ)

/-- The coefficient is chosen independently of the three rows and the observed primary. -/
theorem Model.shared_expansion (h : TransferRegime M) (hd : 128 ≤ d) (δ : ℝ) :
    ∃ χ : ℝ, |χ| ≤ M.transferTripleFactor δ ∧ ∀ i j k : Fin n, i ≠ j → ∀ Y : Data n d,
      |M.changeCov δ i j i k (primary Y) - M.removed i i Y * χ| ≤
        M.transferTripleFactor δ *
          (tripleMass M.units.mat i j k * M.loadMax i j i k Y + M.loadMax i j i k Y ^ 2) := by
  have hw (j) : |M.θ j| ≤ b.C := by
    rw [abs_of_pos (b.lower.trans_le (M.θ_bounds j).1)]
    exact (M.θ_bounds j).2
  obtain ⟨χ,hχ,he⟩ := sharedGram_transfer (Fin n) hd b.lower b.upper
    (fun j ↦ (M.θ_bounds j).1) hw δ
  refine ⟨χ,hχ.trans (M.transferTripleFactor_lower h δ),fun i j k hij Y ↦ ?_⟩
  have hh := M.transfer_off h hij δ i k Y
  rw [M.changeCov_endpoint] at hh ⊢
  exact he M.units.psd (tripleMass_nonneg _ _ _ _)
    (sharedTriple_close M.units.psd.1 M.units.diagonal i j k)
    (M.target_pos.le.trans (M.loadMax_lower i j i k Y)) (M.loadMax_gramRemoval i j i k Y)
    (M.transferFactor_nonneg h) hh

end TMO
