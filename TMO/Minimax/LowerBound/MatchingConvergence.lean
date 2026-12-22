/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.LowerBound.MatchingAmplitude
public import TMO.Minimax.MatchingExperiment.Priors.MatchingDistance
public import ELU.Asymptotics.Rates.LogarithmicOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence of the full matching comparison

The first term is controlled by the square root of the maintained
rate. The other two terms vanish with the number of layers and
the number of columns, respectively.
-/

@[expose] public section
open Filter Topology Real
open ELU
namespace TMO

variable {c C : ℝ}

theorem matchingDistance_le {n N s d L : ℕ} (hc : 0 < c) (hc' : c ≤ 1)
    (hs : 0 < s) (hd : 0 < d) (hn : 2 ≤ n) (hN : n ≤ N) (hL : 1 ≤ L) :
    matchingDistance N (d + 1) s L (matchingAmplitude c s d / (1 / 2)) ≤
      2 * √(8 * (s * √d / n)) + s * (1 / 2 : ℝ) ^ L + 2 * √(1 / ((d : ℝ) + 1) ^ 3) := by
  have hp := matchingAmplitude_pos hc hs hd
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hn' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hw : |matchingAmplitude c s d / (1 / 2)| / (L : ℝ) ^ 2 ≤
      2 * matchingAmplitude c s d := by
    rw [abs_of_pos (by positivity)]
    exact (div_le_self (by positivity) (one_le_pow₀ hL')).trans_eq (by ring)
  rw [matchingDistance, matchingCost, Nat.cast_add, Nat.cast_one, mul_add]
  refine add_le_add_left (add_le_add_left ?_ _) _
  calc
    _ ≤ (s : ℝ) * (2 * matchingAmplitude c s d *
        (√(((d : ℝ) + 1) * N) / (N - 1))) := by
        have : 0 < (N : ℝ) - 1 := by linarith
        gcongr
    _ = 2 * (s * matchingAmplitude c s d * (√(((d : ℝ) + 1) * N) / (N - 1))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (matchingAmplitude_ratio hc hc' hs hd hn hN)
      (by norm_num)

theorem matchingDistance_eventually {ι : Type*} {l : Filter ι} {n s d : ι → ℕ}
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 2 / log 2 < C)
    (hn : Tendsto n l atTop) (hs : Tendsto s l atTop) (hd : Tendsto d l atTop)
    (hr : Tendsto (fun i ↦ (s i : ℝ) * √(d i) / n i) l (𝓝 0)) :
    ∀ᶠ i in l, ∀ N ≥ n i, matchingDistance N (d i + 1) (s i) (logOrder C (s i))
      (matchingAmplitude c (s i) (d i) / (1 / 2)) ≤ 1 / 4 := by
  have hC' : 0 < C := lt_trans (div_pos (by norm_num) (log_pos (by norm_num))) hC
  have hd' : Tendsto (fun i ↦ (d i : ℝ) + 1) l atTop :=
    tendsto_atTop_mono (fun i ↦ le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hd)
  have hfirst := ((hr.const_mul 8).sqrt).const_mul 2
  have htail := (tendsto_logOrder_tail hC).comp hs
  have hlast := (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hd')).sqrt).const_mul 2
  have h := (hfirst.add htail).add hlast
  simp only [mul_zero, sqrt_zero, add_zero] at h
  filter_upwards [hn.eventually (eventually_ge_atTop 2), hs.eventually (eventually_gt_atTop 0),
    hd.eventually (eventually_gt_atTop 0), h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) <
      1 / 4))] with i hni hsi hdi hi N hN
  exact (matchingDistance_le hc hc' hsi hdi hni hN (logOrder_pos hC' _)).trans
    (le_of_lt hi)

end TMO
