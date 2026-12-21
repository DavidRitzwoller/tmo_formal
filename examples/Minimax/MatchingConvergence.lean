import TMO.Minimax.LowerBound.MatchingConvergence

open TMO
open ELU Real Filter Topology

-- The comparison holds at a common order for both possible ambient sizes.
example {ι : Type*} {l : Filter ι} {n s d : ι → ℕ}
    (hn : Tendsto n l atTop) (hs : Tendsto s l atTop) (hd : Tendsto d l atTop)
    (hr : Tendsto (fun i ↦ (s i : ℝ) * √(d i) / n i) l (𝓝 0)) :
    ∀ᶠ i in l,
      let L := logOrder (4 / log 2) (s i)
      let θ := matchingAmplitude (1 / 32) (s i) (d i)
      matchingDistance (n i) (d i + 1) (s i) L (2 * θ) ≤ 1 / 4 ∧
      matchingDistance (n i + 1) (d i + 1) (s i) L (2 * θ) ≤ 1 / 4 ∧
      16 * (L : ℝ) ^ 4 / (s i) ≤ 1 / 8 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hC : 2 / log 2 < 4 / log 2 := by gcongr; norm_num
  have hv := ((tendsto_logOrder_pow_div (by positivity : 0 < 4 / log 2) 4).comp hs).const_mul 16
  rw [mul_zero] at hv
  filter_upwards [matchingDistance_eventually (by norm_num : (0 : ℝ) < 1 / 32)
    (by norm_num) hC hn hs hd hr, hv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8))]
    with i h hi
  dsimp only
  have he (x : ℝ) : 2 * x = x / (1 / 2) := by ring
  rw [he (matchingAmplitude _ _ _), mul_div_assoc]
  exact ⟨h _ le_rfl, h _ (Nat.le_succ _), hi.le⟩
