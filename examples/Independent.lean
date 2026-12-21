import TMO.RiskApproximation
import TMO.EndpointEstimationConsistency
import TMO.ConsistentRegretMinimization
import TMO.BiasApproximation
import TMO.Shared.Projection.WeightedProjection
import TMO.Reparametrization
import TMO.Bias.Oracle.OracleApproximation
import ELU.Probability.Gaussian.Arrays.GaussianProduct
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
  reparametrization.{0}.1 (independent 3 2 (by decide)) (by decide) (by decide) η hη

open Filter Real
open scoped Topology

noncomputable def array : ModelArray bounds ℕ where
  n t := t + 3
  d t := t + 3
  s _ := 1
  law t := independent (t + 3) (t + 3) (by omega)

theorem array_target (t : ℕ) : (array.law t).V = 1 / (array.n t : ℝ) :=
  le_antisymm (Model.target_bounds _).2 (Model.target_bounds _).1

-- An array with linearly many independent outcomes satisfies all three
-- endpoint conditions. Both logarithmic conditions reduce to log n / n.
theorem array_rates : EndpointRates array atTop := by
  have hn : Tendsto array.n atTop atTop := tendsto_add_atTop_nat 3
  have hc : Tendsto (fun t ↦ (array.n t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hl : Tendsto (fun t ↦ log (array.n t : ℝ) / array.n t) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hc
  refine ⟨⟨hn, hn⟩, ?_, ?_, ?_⟩
  · simpa only [array, Nat.cast_one] using hc.const_div_atTop 1
  · apply hl.congr'
    filter_upwards with t
    have ht : 0 < (array.n t : ℝ) := by simp [array]; positivity
    rw [array_target, one_div, inv_inv]
    change _ = (array.n t : ℝ) * _ * _
    field_simp
  · simp only [array_target, one_div, inv_inv]
    exact hl

-- Conditioning changes neither the trace nor the Frobenius scale when
-- the primary is independent of every auxiliary.
example (n d : ℕ) (hn : 3 ≤ n) :
    ∑ j, (independent n d hn).θ j = (d : ℝ) := by
  rw [Model.θ_trace]
  simp [independent, identityFactor,
    fun j : Fin d ↦ (Fin.succ_ne_zero j).symm]

example (n d : ℕ) (hn : 3 ≤ n) (hd : 0 < d) :
    (independent n d hn).auxRatio = 1 := by
  let M := independent n d hn
  have he : (∑ j, M.θ j ^ 2) = M.blockSq := by
    unfold Model.θ
    rw [sum_eigenvalues_sq]
    simp [Model.blockSq, Model.auxCov, residualCov, M, independent, identityFactor,
      Matrix.one_apply, fun j : Fin d ↦ (Fin.succ_ne_zero j).symm]
  have hp : 0 < M.blockSq := he ▸ M.θ_sq_pos hd
  change M.auxRatio = _
  rw [M.auxRatio_eq hd, he, div_self (Real.sqrt_pos.mpr hp).ne']

-- Every fixed positive index, with no upper bound on it.
example (η : ℝ) (hη : 0 < η) :
    Tendsto (fun t ↦ (array.law t).endpoint η / (array.law t).endpointScale η)
      atTop (𝓝 1) :=
  reparametrization.2 array_rates η hη

-- At index one, the first term is the projection limit already
-- checked above. The second term equals the reciprocal square root.
theorem array_bias_rates : BiasRates array atTop 1 := by
  have hn : Tendsto (fun t ↦ (array.n t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp array_rates.units
  have hs : Tendsto (fun t ↦ (array.s t : ℝ) * √(array.d t) / array.n t) atTop (𝓝 0) := by
    apply ((Real.tendsto_sqrt_atTop.comp hn).const_div_atTop 1).congr'
    filter_upwards with t
    have ht : 0 < (array.n t : ℝ) := by simp [array]; positivity
    change 1 / √(array.n t) = ((1 : ℕ) : ℝ) * √(array.n t) / array.n t
    rw [Nat.cast_one, one_mul]
    field_simp
    rw [Real.sq_sqrt ht.le]
  refine ⟨array_rates.toGrowth, ?_⟩
  simpa only [one_add_one_eq_two, Real.rpow_two, add_zero] using array_rates.projection.add hs

-- For equal dimensions, the uniform error bound simplifies to
-- a constant times the reciprocal square root of the sample size.
example : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop, ∀ (i k : Fin (array.n t)) (δ : ℝ), 0 ≤ δ →
    |(array.law t).oracleQ i k δ - (array.law t).Q i k δ| ≤ K / √(array.n t) := by
  obtain ⟨K, hk, ha⟩ := array_rates.toGrowth.oracle_approximation
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [ha] with t ht i k δ hδ
  refine (ht i k δ hδ).trans_eq ?_
  rw [array_target]
  have hn : (0 : ℝ) < array.n t := (array.law t).n_pos
  change K * (1 / √(array.n t) + 1 / (array.n t : ℝ) * √(array.n t)) = _
  have he : 1 / (array.n t : ℝ) * √(array.n t) = 1 / √(array.n t) := by
    field_simp
    rw [sq_sqrt hn.le]
  rw [he]
  ring

-- For the identity factors the projection bound simplifies at every
-- positive integer order and needs no large-sample restriction.
example (n d : ℕ) (hn : 3 ≤ n) (i k : Fin n) {m : ℕ} (hm : 0 < m) :
    let M := independent n d hn
    lpNorm (M.entryChange i k) (2 * m) M.P ≤ 24 * m / (n : ℝ) := by
  let M := independent n d hn
  have hv : M.V = 1 / (n : ℝ) := le_antisymm M.target_bounds.2 M.target_bounds.1
  refine (M.projection_moments i k hm).2.trans_eq ?_
  rw [hv]
  simp [Bounds.momentConstant, bounds, div_eq_mul_inv]

-- With one auxiliary per unit and index one, the uniform bias error
-- is bounded by a constant times log(n)/n + 2/sqrt(n).
theorem array_bias_rate (t : ℕ) :
    (array.law t).biasRate 1 = log (array.n t : ℝ) / array.n t + 2 / √(array.n t) := by
  have hn : (0 : ℝ) < array.n t := (array.law t).n_pos
  rw [Model.biasRate, array_target, one_add_one_eq_two, rpow_two, one_div, inv_inv]
  change (array.n t : ℝ) * _ * _ + 1 / √(array.n t) +
    ((1 : ℕ) : ℝ) * √(array.n t) / array.n t = _
  have ht : √(array.n t) / array.n t = 1 / √(array.n t) := by
    field_simp
    rw [sq_sqrt hn.le]
  rw [Nat.cast_one, one_mul, ht]
  field_simp
  ring

example : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop,
    sSup ((fun δ ↦ |((array.law t).bias δ - (array.law t).B δ) / (array.law t).V|) ''
      (array.law t).thresholds 1) ≤
        K * (log (array.n t : ℝ) / array.n t + 2 / √(array.n t)) := by
  obtain ⟨K,hK,he⟩ := bias_approximation.{0} bounds 1 zero_le_one le_rfl
  refine ⟨K,hK,?_⟩
  filter_upwards [he array_bias_rates] with t ht
  rwa [← array_bias_rate]

-- For the same array the first and third terms of the standard
-- deviation rate agree. The sparsity term is a fourth root.
theorem array_risk_rate (t : ℕ) :
    (array.law t).riskRate 1 = 2 / √(array.n t) +
      √(log (array.n t : ℝ) / array.n t) + √(1 / √(array.n t)) := by
  have hn : (0 : ℝ) < array.n t := (array.law t).n_pos
  rw [Model.riskRate, ← (array.law t).sqrt_floor 1, rpow_one, array_target,
    one_add_one_eq_two, rpow_two, one_div, inv_inv, Real.sqrt_inv]
  change (√(array.n t))⁻¹ + √((array.n t : ℝ) * _ * _) + 1 / √(array.n t) +
    √(((1 : ℕ) : ℝ) * √(array.n t) / array.n t) = _
  have ht : √(array.n t) / array.n t = 1 / √(array.n t) := by
    field_simp
    rw [sq_sqrt hn.le]
  have hl : (array.n t : ℝ) * (array.n t : ℝ)⁻¹ ^ 2 * log (array.n t : ℝ) =
      log (array.n t : ℝ) / array.n t := by field_simp
  rw [Nat.cast_one, one_mul, ht, hl]
  ring

example : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop,
    sSup ((fun δ ↦ √(Var[fun Y ↦ estimate Y 0 δ; (array.law t).P]) / (array.law t).V) ''
      (array.law t).thresholds 1) ≤ K * (2 / √(array.n t) +
        √(log (array.n t : ℝ) / array.n t) + √(1 / √(array.n t))) := by
  obtain ⟨K,hK,he⟩ := standard_deviation_bound.{0} bounds 1 zero_lt_one le_rfl
  refine ⟨K,hK,?_⟩
  filter_upwards [he array_bias_rates] with t ht
  rwa [← array_risk_rate]

-- The diagonal pairs alone contribute to the Gaussian approximation.
noncomputable def diagonalBias (t : ℕ) (δ : ℝ) : ℝ :=
  gaussianTail δ 1 ((array.law t).v₀ * 2) - gaussianTail δ 0 (array.law t).v₀ - 1

theorem array_relative_bias (t : ℕ) (δ : ℝ) :
    |(array.law t).B δ| / (array.law t).V = |diagonalBias t δ| := by
  let M := array.law t
  have hn := (array.law t).n_pos
  have hu (i j : Fin (array.n t)) : M.units.mat i j = if i = j then 1 else 0 :=
    Matrix.one_apply
  have he (i : Fin (array.n t)) :
      (∑ j, M.units.mat i j * (M.Q i j δ - 1)) = diagonalBias t δ := by
    simp only [hu, ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ, ite_true]
    rw [Model.Q, M.units.diagonal, one_pow, one_add_one_eq_two]
    rfl
  have hB : M.B δ = diagonalBias t δ * M.V := by
    change (∑ i, ∑ j, M.units.mat i j * (M.Q i j δ - 1)) / (array.n t : ℝ) ^ 2 = _
    rw [show M.V = 1 / (array.n t : ℝ) from array_target t]
    simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  change |M.B δ| / M.V = _
  rw [hB, abs_mul, abs_of_pos M.target_pos, mul_div_cancel_right₀ _ M.target_pos.ne']

example : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop,
    sSup ((fun δ ↦ abs ((array.law t).risk δ - |diagonalBias t δ|)) ''
      (array.law t).thresholds 1) ≤ K * (2 / √(array.n t) +
        √(log (array.n t : ℝ) / array.n t) + √(1 / √(array.n t))) := by
  obtain ⟨K,hK,he⟩ := risk_approximation.{0} bounds 1 zero_lt_one le_rfl
  refine ⟨K,hK,?_⟩
  filter_upwards [he array_bias_rates] with t ht
  simpa only [array_relative_bias, array_risk_rate] using ht

-- Use fewer outcomes for Theorem 5.1. For m = t+3 take n = m⁴ and d = m².
noncomputable def regretArray : ModelArray bounds ℕ where
  n t := (t + 3) ^ 4
  d t := (t + 3) ^ 2
  s _ := 1
  law t := independent _ _ (le_trans (by omega : 3 ≤ t + 3) (Nat.le_self_pow (by decide) _))

theorem regret_rates : RegretRates regretArray atTop := by
  have hm : Tendsto (fun t : ℕ ↦ t + 3) atTop atTop := tendsto_add_atTop_nat 3
  refine ⟨⟨(tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hm,
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hm⟩, ?_, ?_⟩
  · intro t x _
    have ha (i j) : 0 ≤ (regretArray.law t).units.mat i j := by
      change 0 ≤ (1 : Matrix (Fin (regretArray.n t)) (Fin (regretArray.n t)) ℝ) i j
      simp [Matrix.one_apply]; split <;> norm_num
    constructor
    · apply div_nonneg _ (sq_nonneg _)
      exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ by
        split
        · exact ha i j
        · exact le_rfl
    · refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by
        split
        · exact le_rfl
        · exact ha i j
  let m (t : ℕ) : ℝ := ↑(t + 3)
  have ht : Tendsto m atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have h1 : Tendsto (fun t ↦ log (m t) ^ ((3 : ℝ) / 2) / m t) atTop (𝓝 0) := by
    have hl := (isLittleO_log_rpow_rpow_atTop (3 / 2) zero_lt_one).tendsto_div_nhds_zero
    refine (hl.comp ht).congr fun t ↦ ?_
    simp only [Function.comp_apply, rpow_one]
  have h2 := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h3 := (((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp ht).const_div_atTop 1).sqrt
  have he := ((h1.const_mul ((4 : ℝ) ^ ((3 : ℝ) / 2))).add (h2.const_mul 4)).add h3
  simp only [mul_zero, zero_add, sqrt_zero, Function.comp, id_eq] at he
  apply he.congr'
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with t ht'
  have hp : 0 < m t := zero_lt_one.trans_le ht'
  have hv : (regretArray.law t).V = 1 / (regretArray.n t : ℝ) :=
    le_antisymm (Model.target_bounds _).2 (Model.target_bounds _).1
  have hn : (regretArray.n t : ℝ) = m t ^ 4 := Nat.cast_pow _ _
  have hd : (regretArray.d t : ℝ) = m t ^ 2 := Nat.cast_pow _ _
  rw [Model.regretRate, hv, hn, hd, one_div (m t ^ 4), inv_inv, log_pow, Nat.cast_ofNat,
    sqrt_sq hp.le, mul_rpow (by norm_num) (log_nonneg ht')]
  rw [show m t ^ 2 * (m t ^ 4)⁻¹ = (m t ^ 2)⁻¹ by field_simp, sqrt_inv, sqrt_sq hp.le]
  rw [show (regretArray.s t : ℝ) = 1 from Nat.cast_one, one_mul,
    show m t / m t ^ 4 = 1 / m t ^ 3 by field_simp]
  ring

example {g : ℕ} (G : Grid g) :
    IsBigOp (fun t ↦ (regretArray.law t).P) atTop
      (fun t Y ↦ let M := regretArray.law t
                 M.gridRisk G (M.selector G Y) - M.gridRisk G (M.riskOracle G))
      (fun t ↦ (regretArray.law t).regretBound G) :=
  (consistent_regret_minimization regret_rates G).2

-- With independent columns and independent units the target is 1/n.
-- A pilot of 2/n has a relative error of one at every sample size.
-- The endpoint estimator still has vanishing relative error.
example {η ε : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hε : 0 < ε) :
    Tendsto (fun t ↦ (array.law t).P.real
      {Y | ε < |estimatedEndpoint η (2 / array.n t) Y / (array.law t).endpoint η - 1|})
      atTop (𝓝 0) := by
  let p := fun t (_ : Data (array.n t) (array.d t)) ↦ 2 / (array.n t : ℝ)
  have he (t : ℕ) (Y : Data (array.n t) (array.d t)) : p t Y = 2 * (array.law t).V := by
    rw [array_target, mul_one_div]
  have hp : PilotRate array atTop (fun t ↦ (array.law t).P) p := by
    refine ⟨fun _ ↦ measurable_const, ?_, 1, 2, zero_lt_one, by norm_num, ?_⟩
    · intro t
      filter_upwards with Y
      rw [he t Y]
      exact mul_pos (by norm_num) (array.law t).target_pos
    · apply tendsto_const_nhds.congr
      intro t
      have hu := (array.law t).target_pos
      simp only [he, one_mul, le_refl, and_true, show (array.law t).V ≤
        2 * (array.law t).V by linarith, Set.ofPred_true, probReal_univ]
  exact endpoint_estimation_consistency array_rates hη (D := fun _ ↦ id)
    (fun t ↦ MeasurePreserving.id (array.law t).P) hp ε hε

end IndependentExample
