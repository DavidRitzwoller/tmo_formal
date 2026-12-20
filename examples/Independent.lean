import TMO.ScreeningContinuity
import ELU.Probability.GaussianProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open TMO ELU MeasureTheory ProbabilityTheory Finset

namespace IndependentExample

def bounds : Bounds := ⟨1, 1, by norm_num, by norm_num⟩

noncomputable def identityFactor (m : ℕ) : Correlation bounds m where
  mat := 1
  psd := Matrix.PosSemidef.one
  diagonal := by simp
  lower := by
    intro x
    simp [Matrix.one_apply, bounds, mul_ite, ite_mul, sq]
  upper := by
    intro x
    simp [Matrix.one_apply, bounds, mul_ite, ite_mul, sq]

noncomputable def column (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

instance (n : ℕ) : IsGaussian (column n) := isGaussian_pi _

theorem second (n : ℕ) (i : Fin n) : MemLp (fun x ↦ x i) 2 (column n) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i)

noncomputable def independent (n d : ℕ) (hn : 3 ≤ n) : Model bounds n d 1 where
  P := Measure.pi fun _ ↦ column n
  gaussian := isGaussian_pi _
  mean := fun _ ↦ 0
  mean_eq := by
    intro j i
    rw [integral_comp_eval (μ := fun _ : Fin (d + 1) ↦ column n) (f := fun x : Fin n → ℝ ↦ x i) (i := j) (second n i).aestronglyMeasurable]
    unfold column
    rw [integral_eval, integral_id_gaussianReal]
  units := identityFactor n
  outcomes := identityFactor (d + 1)
  proportional := by
    intro j j' i i'
    rw [covariance_pi_eval (fun _ : Fin (d + 1) ↦ column n)
      (fun x ↦ x i) (fun x ↦ x i') j j' (second n i) (second n i')]
    unfold column
    rw [covariance_standardGaussian_pi]
    simp [identityFactor, Matrix.one_apply, mul_ite]
  sparsity_pos := le_rfl
  sparsity_lt := by omega
  sparse := by
    intro i
    have he : {k ∈ (univ : Finset (Fin n)) | k ≠ i ∧ (identityFactor n).mat i k ≠ 0} = (∅ : Finset (Fin n)) := by
      ext k
      simp [identityFactor, Matrix.one_apply, eq_comm]
    rw [he]
    simp
  balance := by
    intro i
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp [identityFactor, Matrix.one_apply, bounds, apply_ite abs]
    field_simp
    exact le_rfl

example (n d : ℕ) (hn : 3 ≤ n) :
    Var[fun Y ↦ sampleMean (Y 0); (independent n d hn).P] = 1 / (n : ℝ) := by
  rw [Model.variance_mean]
  exact le_antisymm (Model.target_bounds _).2 (Model.target_bounds _).1

example (n d : ℕ) (hn : 3 ≤ n) (δ : ℝ) :
    MemLp (fun Y ↦ estimate Y 0 δ) 2 (independent n d hn).P :=
  Model.memLp_estimate _ _ _

-- The finite conclusion includes the three-unit boundary and permits a
-- nonnegative real index, with the actual infimum as the left endpoint.
example (η : ℝ) (hη : 0 ≤ η) :
    let M := independent 3 2 (by decide)
    (M.thresholds η).Nonempty ∧ M.thresholds η = Set.Ici (M.endpoint η) :=
  Model.reparametrization_ray _ (by decide) (by decide) hη

end IndependentExample
