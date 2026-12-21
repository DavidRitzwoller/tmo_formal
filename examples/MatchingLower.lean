import TMO.Minimax.LowerBound.MinimaxLower

open TMO Filter Real

-- If d is eventually at most s squared, the minimum in part (i)
-- equals one. The remaining rate is the reciprocal squared logarithm.
example {T : Type*} {l : Filter T} {n d s : T → ℕ}
    (h : MinimaxRates n d s l) (hd : ∀ᶠ i in l, d i ≤ s i ^ 2) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ i in l,
      ENNReal.ofReal (k / log (s i) ^ 2) ≤
        minimaxRisk (Bounds.common (1 / 2) (by norm_num)) (n i) (d i) (s i) := by
  obtain ⟨k,hk,hl⟩ := minimax_lower (b := Bounds.common (1 / 2) (by norm_num))
    (by norm_num [Bounds.common]) (by norm_num [Bounds.common])
  refine ⟨k,hk,?_⟩
  filter_upwards [hl h, hd, h.dimensions] with i hi hd' hdim
  have hd0 : 0 < d i := hdim.2.2.1
  have hs : √(d i) ≤ (s i : ℝ) := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by exact_mod_cast hd'⟩
  rw [min_eq_right ((one_le_div (by positivity)).mpr hs), mul_one, ← mul_div_assoc,
    mul_one] at hi
  exact hi
