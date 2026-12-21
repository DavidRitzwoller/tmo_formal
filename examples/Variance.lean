import TMO.Variance.ConditionalVariance.NullPairs.NullCrossRate
import TMO.Variance.ConditionalVariance.SupportedPairs.SupportedCrossRate
import TMO.Variance.ConditionalVariance.SupportedPairs.FourRowMoments
import TMO.Variance.ConditionalVariance.RepeatedIndices.RepeatedContribution
import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalRate
import Mathlib.Tactic.FieldSimp
import TMO.Variance.ConditionalVariance.RepeatedIndices.EqualPairContribution
import Mathlib.Tactic.Ring
import TMO.Variance.ConditionalVariance.Clipping.ClippingBound
import TMO.Variance.ConditionalVariance.CenteredContribution
import TMO.Variance.ConditionalMean.ConditionalMeanBound
import TMO.Variance.PopulationOracle.PopulationSupport
import TMO.Variance.VarianceReduction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open TMO ELU MeasureTheory ProbabilityTheory Finset

-- Exact cancellation at the lower edge of the zero-index ray.
-- Each of the three terms in the standard deviation decomposition vanishes.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) :
    Var[M.populationEstimate 0; M.P] = 0 ∧
    lpNorm (M.feasibleMean 0 - M.populationMean 0) 2 M.P = 0 ∧ M.meanCondVar 0 = 0 := by
  have he : M.populationEstimate 0 = (fun Y ↦ estimate Y 0 0) := by
    funext Y
    simp only [Model.populationEstimate, estimate, abs_nonneg, ite_true, primaryProduct, primary]
  have vz : Var[fun _ ↦ (0 : ℝ); M.P] = 0 := by
    rw [variance_eq_integral measurable_const.aemeasurable]
    simp
  have hz := M.total_variance 0
  have h0 := M.meanCondVar_nonneg 0
  have hv := variance_nonneg (M.feasibleMean 0) M.P
  simp only [estimate_zero, vz] at hz
  refine ⟨?_, ?_, by linarith⟩
  · rw [he]
    simp only [estimate_zero, vz]
  · rw [Model.populationMean, Model.feasibleMean, he, sub_self, lpNorm_zero]

-- Two rows with zero spatial correlation have independent population
-- screening energies, even though the primary products use the sample mean.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) (i k : Fin n)
    (hik : M.units.mat i k = 0) (δ : ℝ) :
    M.populationJoint δ i i k k = M.H δ 1 1 ^ 2 := by
  have he := M.population_cov_zero δ i i k k hik hik hik hik
  rw [Model.populationDependence, eventCov, sub_eq_zero, M.population_H, M.population_H,
    M.units.diagonal, M.units.diagonal, ← sq] at he
  exact he

-- For any admissible spatial matrix at zero
-- threshold all three conditional mean contributions vanish individually.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) :
    M.β 0 • pairAverage M.meanScale = 0 ∧
    pairAverage (M.meanSupport 0) = 0 ∧ pairAverage (M.meanRemainder 0) = 0 := by
  have he : M.β 0 = 0 := by simp [Model.β, Model.H, gaussianGramTail, abs_nonneg]
  have hc (i j : Fin n) (Y : Data n d) : M.populationChange i j 0 Y = 0 := by
    simp [Model.populationChange, Model.feasibleH, Model.H, gaussianGramTail, abs_nonneg]
  have hs (i j : Fin n) : M.meanSupport 0 i j = 0 := by
    funext Y
    unfold Model.meanSupport
    split <;> simp [hc]
  have hr (i j : Fin n) : M.meanRemainder 0 i j = 0 := by
    funext Y
    unfold Model.meanRemainder
    split <;> simp [Model.rawRemainder, hc, he]
  simp [pairAverage_smul, hs, hr, he]

-- At the zero threshold both selections are sure events, including for
-- a singular covariance or repeated labels. The signed change also vanishes.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) :
    M.fixedContribution M.centeredCov 0 = 0 ∧ M.projectedContribution 0 = 0 := by
  have hz (K : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) : M.Ψ K 0 i j k l = 0 := by
    have := centeredArrayLaw_probability (Fin d) (pairBlock K i j k l)
    simp [Model.Ψ, weightedGramCov, eventCov, weightedGramEvent, abs_nonneg]
  simp [Model.fixedContribution, Model.projectedContribution, Model.selectionChange, hz]

-- With all four labels equal, one retained diagonal increment is
-- sufficient to eliminate the clipping error for both events.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) (δ : ℝ) (Y : Data n d)
    (i : Fin n) (h : |M.entryChange i i Y| ≤ b.clipRadius) :
    M.clippingChange δ i i i i Y = 0 := by
  apply M.clippingChange_zero
  intro a
  have he (u : pairRows i i i i) : u.val = i := by simpa [pairRows] using u.property
  simpa only [Model.blockEntry, he] using h

-- Reversing the two labels leaves the same indicator, so the covariance
-- is exactly a Bernoulli variance even at a spatial null.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) (i k : Fin n)
    (hik : M.units.mat i k = 0) (δ : ℝ) :
    M.Ψ M.units.mat δ i k k i = M.H δ 1 0 * (1 - M.H δ 1 0) := by
  rw [M.Ψ_right, M.population_Ψ, Model.populationDependence, eventCov,
    Set.inter_self, M.population_H, hik]
  ring

-- At equal dimensions and sparsity one, the diagonal part divided by
-- the squared target has the inverse square root rate.
example {b : Bounds} {n : ℕ} (M : Model b n n 1) (h : VarianceRegime M)
    {η δ : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η) :
    |quadPart (fun i j k l ↦ i = j ∨ k = l) (M.clippedTerm δ)| / M.V ^ 2 ≤
      (2 * b.diagonalRowConstant / b.c ^ 2) / Real.sqrt n := by
  have ht := M.diagonal_pair_bound h h0 h1 hδ
  have hn := M.n_pos
  have hp := M.target_pos
  have hc := b.lower
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  refine (div_le_div_of_nonneg_right ht (sq_nonneg _)).trans_eq ?_
  rw [Nat.cast_one, one_mul]
  field_simp
  rw [Real.sq_sqrt hn.le]

-- At the endpoint the variance rate has the full first power of V
-- in the marginal term and the second power in the logarithmic term.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) (h : VarianceRegime M)
    {δ : ℝ} (hδ : δ ∈ M.thresholds 1) :
    |M.classTwo δ| / M.V ^ 2 ≤ b.repeatedConstant *
      (M.V + s * Real.sqrt d / n + d * M.V ^ 2 * Real.log M.V⁻¹) := by
  have ht := M.classTwo_bound h zero_le_one le_rfl hδ
  rw [Model.conditionalRate, Real.rpow_one, one_add_one_eq_two, Real.rpow_two] at ht
  rw [div_le_iff₀ (sq_pos_of_pos M.target_pos)]
  exact ht.trans_eq (by ring)

-- When the centered cross block vanishes, the linear term disappears.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) (h : VarianceRegime M) (δ : ℝ)
    {i j k l : Fin n} (hd : fourDistinct i j k l)
    (hz : pairCross M.centeredCov i j k l = 0) :
    |M.clippedTerm δ i j k l| ≤ 32 * b.crossFactor * (b.blockSecond * M.V ^ 2) := by
  have ht := M.four_row_weighted h hd δ
  unfold Model.fourCoefficient at ht
  rw [hz] at ht
  simpa [crossSize] using ht

-- With a single possible off-diagonal neighbor, the third class
-- has a bound independent of the threshold index.
example {b : Bounds} {n d : ℕ} (M : Model b n d 1) (h : VarianceRegime M) (δ : ℝ) :
    |M.classThree δ| / M.V ^ 2 ≤ 36 * b.supportCross * (Real.sqrt d / n) := by
  rw [div_le_iff₀ (sq_pos_of_pos M.target_pos)]
  exact (M.classThree_bound h δ).trans_eq (by rw [Nat.cast_one]; ring)

-- If a centered cross entry vanishes, the change of the margins
-- at that entry has zero remainder even after clipping.
example {b : Bounds} {n d s : ℕ} (M : Model b n d s) (h : VarianceRegime M)
    {i j k l : Fin n} (hd : disjointZeros (fun i j ↦ M.units.mat i j) i j k l)
    {η δ : ℝ} (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η) (Y : Data n d)
    (p : CrossPosition) (hz : pairCross M.centeredCov i j k l p.1 p.2 = 0) :
    M.marginError δ i j k l Y p = 0 := by
  have ht := M.marginError_le h hd h1 hδ Y p
  simp only [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] at ht
  exact abs_nonpos_iff.mp ht

-- At equal dimensions with sparsity one the restricted correction
-- is smaller than the squared target by a square root factor.
example {b : Bounds} {n : ℕ} (M : Model b n n 1) (h : VarianceRegime M) (δ : ℝ) :
    |quadPart (disjointZeros (fun i j ↦ M.units.mat i j)) (M.fourEffect δ)| / M.V ^ 2 ≤
      36 * b.restrictedLinear / Real.sqrt n := by
  rw [div_le_iff₀ (sq_pos_of_pos M.target_pos)]
  have hn := M.n_pos
  have hs := Real.sqrt_pos.mpr hn
  refine (M.restricted_fourEffect h δ).trans_eq ?_
  rw [Nat.cast_one, one_mul]
  field_simp
  rw [Real.sq_sqrt hn.le]
