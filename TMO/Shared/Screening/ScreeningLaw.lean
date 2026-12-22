/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.GaussianRepresentation.OracleRotation
public import TMO.Shared.Projection.WeightedProjection
public import ELU.Probability.Gaussian.GramMatrices.Tails.GaussianGramTail
public import ELU.Probability.Conditional.WeightedSelection
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Exact screening probabilities for the two residualizations

The function H is the closed absolute tail in `eq: feasible screening tail`.
Use the eigenvalues of the auxiliary residual covariance for both rules.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Average of the weighted correlated products in the reference law. -/
noncomputable def Model.H (δ a r : ℝ) : ℝ := gaussianGramTail M.θ δ a r

/-- Scale derivative at unit scale and zero correlation. -/
noncomputable def Model.β (δ : ℝ) : ℝ := deriv (fun a ↦ M.H δ a 0) 1

/-- Change in the pair scale under the feasible projection. -/
noncomputable def Model.Δψ (i k : Fin n) (Y : Data n d) : ℝ :=
  ψ (M.projectedCov (primary Y)) i k - ψ M.centeredCov i k

/-- Change in the conditional screening probability. -/
noncomputable def Model.ΔH (i k : Fin n) (δ : ℝ) (Y : Data n d) : ℝ :=
  M.H δ (ψ (M.projectedCov (primary Y)) i k) (ρ (M.projectedCov (primary Y)) i k) -
    M.H δ (ψ M.centeredCov i k) (ρ M.centeredCov i k)

theorem Model.H_range (δ a r : ℝ) : M.H δ a r ∈ Set.Icc (0 : ℝ) 1 :=
  gaussianGramTail_range _ _ _ _

/-- Oracle screening uses the original centered spatial covariance. -/
theorem Model.oracle_H (i k : Fin n) (δ : ℝ) :
    M.oracleProb i k δ = M.H δ (ψ M.centeredCov i k) (ρ M.centeredCov i k) := by
  obtain ⟨G, hg, -, he⟩ := M.oracle_representation
  unfold oracleProb
  simp_rw [he]
  exact hg.gram_tail M.θ i k δ

/-- The feasible probability at a fixed primary vector in
`eq: feasible conditional screening representations`. -/
theorem Model.projected_H (x : Fin n → ℝ) (i k : Fin n) (δ : ℝ) :
    M.P.real {Y | δ ≤ |projectedScreen x (M.oracle Y) i k|} =
      M.H δ (ψ (M.projectedCov x) i k) (ρ (M.projectedCov x) i k) := by
  obtain ⟨G, hg, -, he⟩ := M.projected_representation x
  simp_rw [he]
  exact hg.gram_tail M.θ i k δ

theorem Model.measurable_change_H (i k : Fin n) (δ : ℝ) :
    Measurable (M.ΔH i k δ) := by
  have hm (j l) := (M.measurable_projectedCov j l).comp (measurable_primary (d := d))
  have hs : Measurable (fun Y : Data n d ↦ ψ (M.projectedCov (primary Y)) i k) :=
    ((hm i i).mul (hm k k)).sqrt
  exact ((measurable_gaussianGramTail M.θ δ).comp
    (hs.prodMk ((hm i k).div hs))).sub_const _

theorem Model.abs_change_H (i k : Fin n) (δ : ℝ) (Y : Data n d) :
    |M.ΔH i k δ Y| ≤ 1 := by
  apply abs_sub_le_iff.mpr
  exact ⟨sub_le_self _ (M.H_range _ _ _).1 |>.trans (M.H_range _ _ _).2,
    sub_le_self _ (M.H_range _ _ _).1 |>.trans (M.H_range _ _ _).2⟩

end TMO
