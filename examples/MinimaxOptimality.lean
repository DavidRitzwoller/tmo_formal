import TMO.MinimaxOptimality

open TMO Filter Real

universe u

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
