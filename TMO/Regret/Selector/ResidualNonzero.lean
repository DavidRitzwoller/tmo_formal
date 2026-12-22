/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.Projection.Projection
import ELU.Probability.Gaussian.Arrays.GaussianAtomless
import ELU.Probability.Distributions.Atomless

/-!
# Nonzero residuals for the sample correlation denominators

We condition on the centered primary vector, as in the proof of
`lem: fixed bank sample correlation normalization`. A nonzero
projected coordinate rules out collinearity.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU
namespace TMO
variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

theorem Model.projected_coordinate_ne {x : Fin n → ℝ} (hx : GoodPrimary x)
    (j : Fin d) (i : Fin n) :
    ∀ᵐ Y ∂M.P, mixRows (projection x) (M.oracle Y) j i ≠ 0 := by
  have hg := ((M.projected_array x).joint.eval j).eval i
  apply gaussian_ae_ne hg _ 0
  rw [← covariance_self hg.aemeasurable, (M.projected_array x).cov]
  exact mul_pos (M.projected_diag_pos hx i) M.aux_posDef.diag_pos

/-- The residual sum of squares of each auxiliary outcome after
regression on the primary outcome and a constant is positive a.s. -/
theorem Model.residual_positive (j : Fin d) :
    ∀ᵐ Y ∂M.P, 0 < ∑ i, residualize (Y j.succ) (Y 0) i ^ 2 := by
  let i : Fin n := ⟨0, by have := M.three_le; omega⟩
  have hx : AEMeasurable (primary (n := n) (d := d)) M.P :=
    (M.centered_array.joint.eval 0).aemeasurable
  have hz := M.oracle_regression.1.joint.aemeasurable
  let f := fun z : (Fin n → ℝ) × (Fin d → Fin n → ℝ) ↦ mixRows (projection z.1) z.2 j i
  have hf : Measurable f := by
    simp only [f, mixRows, projection, Matrix.of_apply, residualWeight]
    fun_prop
  let p := fun z ↦ f z ≠ 0
  have hp : MeasurableSet {z | p z} := (measurableSet_eq_fun hf measurable_const).compl
  have hp' : ∀ᵐ Y ∂M.P, p (primary Y, M.oracle Y) := by
    refine ae_of_indep_sections hx hz M.oracle_regression.2.symm p hp ?_
    filter_upwards [(ae_map_iff hx measurableSet_goodPrimary).mpr M.ae_goodPrimary] with x hx'
    exact (ae_map_iff hz (hp.preimage (measurable_const.prodMk measurable_id))).mpr
      (M.projected_coordinate_ne hx' j i)
  filter_upwards [M.ae_goodPrimary, hp'] with Y hy h
  apply sum_sq_pos_of_ne_zero
  intro he
  apply h
  exact (residualize_eq_project_sub (Y j.succ) (Y 0) (M.outcomes.mat 0 j.succ)
    hy.2.1 i).symm.trans (congrFun he i)

end TMO
