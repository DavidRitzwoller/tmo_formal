import TMO.MinimaxOptimality

open TMO Filter Real
open scoped Topology

universe u

namespace CubicSample

-- Let n = m³, d = m² and s = m. Both endpoint limits reduce to a
-- constant multiple of log(m)/m², and the two branches of the minimum meet.
theorem rates : MinimaxEndpointRates (fun m ↦ m ^ 3) (fun m ↦ m ^ 2) id atTop := by
  have ht : Tendsto (fun m : ℕ ↦ (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun m : ℕ ↦ log m / (m : ℝ) ^ 2) atTop (𝓝 0) := by
    have hd := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 2 by norm_num)).tendsto_div_nhds_zero
    refine (hd.comp ht).congr fun m ↦ ?_
    simp only [Function.comp_apply, rpow_two]
  refine ⟨⟨tendsto_pow_atTop (by decide), tendsto_pow_atTop (by decide), tendsto_id, ?_⟩, ?_, ?_⟩
  · apply (ht.const_div_atTop 1).congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [id_eq, Nat.cast_pow, sqrt_sq (Nat.cast_nonneg m)]
    field_simp
  · have h := hl.const_mul 2
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [id_eq, Nat.cast_pow]
    rw [show (m : ℝ) ^ 3 / m = (m : ℝ) ^ 2 by field_simp, log_pow, Nat.cast_ofNat]
    field_simp
  · have h := hl.const_mul 3
    rw [mul_zero] at h
    apply h.congr
    intro m
    rw [Nat.cast_pow, Nat.cast_pow, log_pow, Nat.cast_ofNat, mul_div_assoc]

example : ∃ k : ℝ, 0 < k ∧ ∀ᶠ m : ℕ in atTop,
    k / log m ^ 2 ≤
      (minimaxRisk (Bounds.common (1 / 2) (by norm_num)) (m ^ 3) (m ^ 2) m).toReal := by
  obtain ⟨k, hk, h⟩ := (minimax_optimality.{0,0} (1 / 2) (by norm_num) (by norm_num)).1
  refine ⟨k, hk, ?_⟩
  filter_upwards [h rates.toMinimaxRates, eventually_gt_atTop 0] with m hle hm
  simpa only [id_eq, Nat.cast_pow, sqrt_sq (Nat.cast_nonneg m),
    div_self (by positivity : (m : ℝ) ≠ 0), min_self, mul_one, mul_one_div] using hle

end CubicSample

-- When d is at least s squared, part (i) compares the minimax
-- risk with the sparse rate. This is the other branch of the minimum.
example {T : Type u} {l : Filter T} {n d s : T → ℕ}
    (h : MinimaxRates n d s l) (hd : ∀ᶠ i in l, s i ^ 2 ≤ d i) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ i in l,
      k * (s i / (√(d i) * log (s i) ^ 2)) ≤
        (minimaxRisk (Bounds.common (1 / 2) (by norm_num)) (n i) (d i) (s i)).toReal := by
  obtain ⟨k,hk,hl⟩ := (minimax_optimality.{u,u} (1 / 2) (by norm_num) (by norm_num)).1
  refine ⟨k,hk,?_⟩
  filter_upwards [hl h, hd, h.dimensions] with i hi hd' hdim
  have hle : (s i : ℝ) ≤ √(d i) := by
    apply le_sqrt_of_sq_le
    exact_mod_cast hd'
  rw [min_eq_left (div_le_one_of_le₀ hle (sqrt_nonneg _))] at hi
  exact le_trans (le_of_eq (by ring)) hi

-- At index one, if a population's endpoint approximation exceeds
-- the standard deviation rate, its excess is controlled uniformly
-- over the class by the structural bound from part (ii).
example {T : Type u} {l : Filter T} {n d s : T → ℕ}
    (h : MinimaxEndpointRates n d s l) :
    ∀ᶠ i in l, ∀ M : Model (Bounds.common (1 / 2) (by norm_num)) (n i) (d i) (s i),
      |M.B (M.endpoint 1)| / M.V ≤
        M.riskRate 1 + 130 * √(log (n i)) * min (s i / √(d i)) 1 := by
  filter_upwards [h.scale (b := Bounds.common (1 / 2) (by norm_num)) zero_lt_one le_rfl]
    with i hi M
  have hm := M.minimax_bias_envelope (hi M)
  rw [add_comm]
  norm_num [Bounds.envelope, Bounds.common] at hm
  exact hm
