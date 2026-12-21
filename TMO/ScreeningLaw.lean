/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module


public import TMO.OracleRotation
public import TMO.WeightedProjection
public import ELU.Probability.GaussianGramTail
public import ELU.Probability.WeightedSelection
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

theorem measurable_primary : Measurable (primary (n := n) (d := d)) := by
  unfold primary center sampleMean
  fun_prop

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

/-- The signed correction is the original primary product times the
difference of the two conditional probabilities, averaged over the data. -/
theorem Model.S_eq_change_H (i k : Fin n) (δ : ℝ) :
    M.S i k δ = ∫ Y, primaryProduct i k Y * M.ΔH i k δ Y ∂M.P := by
  let p (x : Fin n → ℝ) (z : Fin d → Fin n → ℝ) := δ ≤ |projectedScreen x z i k|
  let q (_ : Fin n → ℝ) (z : Fin d → Fin n → ℝ) := δ ≤ |oracleScreen z i k|
  have ht := integral_weighted_selection_change (p := p) (q := q)
    M.oracle_regression.2.symm measurable_primary M.measurable_oracle
    (f := fun x ↦ x i * x k) (by fun_prop) (M.allMoments_primaryProduct i k).integrable
    (measurableSet_le measurable_const (measurable_projectedScreen i k).norm)
    (measurableSet_le measurable_const ((measurable_oracleScreen i k).comp measurable_snd).norm)
  refine Eq.trans ?_ (ht.trans ?_)
  · apply integral_congr_ae
    filter_upwards [M.ae_goodPrimary] with Y hY
    simp only [Set.indicator, Pi.one_apply, Set.mem_ofPred_eq, p, q,
      M.screening_eq_projected Y hY.2.1 i k]
  · apply integral_congr_ae
    filter_upwards with Y
    change primaryProduct i k Y * (M.P.real {W | δ ≤ |projectedScreen
      (primary Y) (M.oracle W) i k|} - M.oracleProb i k δ) = _
    rw [M.projected_H, M.oracle_H]
    rfl

end TMO
