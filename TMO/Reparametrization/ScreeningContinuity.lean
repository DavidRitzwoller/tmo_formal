/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.Projection.Projection
public import TMO.Model.Thresholds
import ELU.Probability.Gaussian.Arrays.GaussianGram
import ELU.Probability.Distributions.Atomless

/-!
# Feasible screening continuity and Lemma 4.1(i)

Given the primary vector, a positive eigenvalue gives an atomless Gaussian
product independent of the other summands. Integrating over the primary
vector removes the conditioning. The tail constraints then give a closed ray.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Atomlessness of the projected statistic for each fixed good primary vector. -/
theorem Model.projected_ae_ne (hd : 0 < d) {x : Fin n → ℝ} (hx : GoodPrimary x)
    (i k : Fin n) (a : ℝ) :
    ∀ᵐ Y ∂M.P, projectedScreen x (M.oracle Y) i k ≠ a := by
  let j : Fin d := ⟨0, hd⟩
  have ht := (M.projected_array x).gram_ae_ne M.aux_posDef.1
    ⟨j, M.aux_posDef.eigenvalues_pos j⟩ (M.projected_diag_pos hx i)
    (M.projected_diag_pos hx k) (a * d)
  filter_upwards [ht] with Y hy
  exact fun he ↦ hy ((div_eq_iff (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)).mp he)

/-- Conditional non-atomicity transfers to the feasible screening statistic.
Each section is evaluated under the marginal law of the oracle array. -/
theorem Model.screening_atomless (hd : 0 < d) : M.ScreeningAtomless := by
  intro i k a
  have hx : AEMeasurable (primary (n := n) (d := d)) M.P :=
    (M.centered_array.joint.eval 0).aemeasurable
  have hz := M.oracle_regression.1.joint.aemeasurable
  let p := fun z : (Fin n → ℝ) × (Fin d → Fin n → ℝ) ↦ projectedScreen z.1 z.2 i k ≠ a
  have hp : MeasurableSet {z | p z} :=
    (measurableSet_eq_fun (measurable_projectedScreen i k) measurable_const).compl
  have hp' : ∀ᵐ Y ∂M.P, p (primary Y, M.oracle Y) := by
    refine ae_of_indep_sections hx hz M.oracle_regression.2.symm p hp ?_
    filter_upwards [(ae_map_iff hx measurableSet_goodPrimary).mpr M.ae_goodPrimary] with x hx'
    exact (ae_map_iff hz (hp.preimage (measurable_const.prodMk measurable_id))).mpr
      (M.projected_ae_ne hd hx' i k a)
  filter_upwards [M.ae_goodPrimary, hp'] with Y hy h
  rw [M.screening_eq_projected Y hy.2.1]
  exact h

/-- Lemma 4.1(i), display labeled `eq: selected threshold ray`. -/
theorem Model.reparametrization_ray (_hn : 3 ≤ n) (hd : 2 ≤ d) {η : ℝ} (_hη : 0 ≤ η) :
    (M.thresholds η).Nonempty ∧ M.thresholds η = Set.Ici (M.endpoint η) :=
  M.thresholds_of_atomless (M.screening_atomless (by omega)) η

end TMO
