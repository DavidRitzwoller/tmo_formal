/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.OracleBank.BlockScreen
public import ELU.Probability.Gaussian.Arrays.GaussianPrincipalLaw

/-!
# Independence of common screens and held-out centered outcomes
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Matrix
namespace TMO
variable {b : Bounds} {n d s m : ℕ} (M : Model b n d s)

/-- Empirically centered outcomes in the held-out set. -/
noncomputable def anchorColumns (e : Fin m ↪ Fin (d + 1)) (Y : Data n d) :=
  fun j ↦ center (Y (e j))

theorem Model.anchorColumns_array (e : Fin m ↪ Fin (d + 1)) :
    GaussianArray M.P (anchorColumns e) M.centeredCov (M.outcomes.mat.submatrix e e) :=
  (M.centered_array.transpose.restrictRows e).transpose

theorem Model.center_populationData (p : Fin (d + 1)) (Y : Data n d) :
    center (M.populationData Y p) = center (Y p) := by
  have hn : 0 < n := by have := M.three_le; omega
  change center (fun i ↦ Y p i - M.mean p) = _
  simp only [sub_eq_add_neg, center_add_const hn]

theorem Model.anchor_independent (δ : ℝ) (e : Fin m ↪ Fin (d + 1)) :
    IndepFun (anchorColumns e) (M.blockWeight δ e) M.P := by
  have hi := (M.population_array.block_regression M.outcomes.posDef e).2
  let f (z : Fin m → Fin n → ℝ) := fun j ↦ center (z j)
  have hf : Measurable f := by unfold f center sampleMean; fun_prop
  have hm := ((blockIndicator_choice (n := n) (d := d) m δ).scale ((n : ℝ) ^ 2)⁻¹).measurable
  have ht := hi.symm.comp hf hm
  simpa only [Function.comp_def, f, M.center_populationData] using! ht

/-- Replacing the singleton screen by a common screen remains independent
of the held-out outcome if the singleton belongs to the common block. -/
theorem Model.anchor_difference_independent (δ : ℝ) (e : Fin m ↪ Fin (d + 1)) (j : Fin m) :
    IndepFun (fun Y : Data n d ↦ center (Y (e j)))
      (fun Y ↦ M.blockWeight δ (singletonBlock (e j)) Y - M.blockWeight δ e Y) M.P := by
  have hi := M.population_array.indep_nested_regressions M.outcomes.posDef e
    (singletonBlock (e j)) (fun _ ↦ ⟨j,rfl⟩)
  let f (z : Fin 1 → Fin n → ℝ) := center (z 0)
  have hf : Measurable f := by unfold f center sampleMean; fun_prop
  have hm := ((blockIndicator_choice (n := n) (d := d) m δ).scale ((n : ℝ) ^ 2)⁻¹).measurable
  have h1 := ((blockIndicator_choice (n := n) (d := d) 1 δ).scale ((n : ℝ) ^ 2)⁻¹).measurable
  let g (z : Data n d × Data n d) :=
    ((n : ℝ) ^ 2)⁻¹ • blockIndicator 1 δ z.1 - ((n : ℝ) ^ 2)⁻¹ • blockIndicator m δ z.2
  have hg : Measurable g := Measurable.of_eval_matrix _ fun _ _ ↦
    (h1.comp measurable_fst).eval_matrix.sub (hm.comp measurable_snd).eval_matrix
  have ht := hi.symm.comp hf hg
  simpa only [Function.comp_def, f, M.center_populationData] using! ht

end TMO
