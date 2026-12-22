/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amplitudes capped by the number of matching layers

Scale the smaller of the two inverse sizes. This gives exact
relative separation and bounds the normalized likelihood parameter.
-/

@[expose] public section
open Real
namespace TMO

noncomputable def matchingAmplitude (c : ℝ) (s d : ℕ) : ℝ :=
  c * min (1 / √d) (1 / (s : ℝ))

variable {c : ℝ} {s d : ℕ}

theorem matchingAmplitude_pos (hc : 0 < c) (hs : 0 < s) (hd : 0 < d) :
    0 < matchingAmplitude c s d := by
  unfold matchingAmplitude
  positivity

theorem matchingAmplitude_eq (c : ℝ) (hs : 0 < s) (d : ℕ) :
    s * matchingAmplitude c s d = c * min (s / √d) 1 := by
  rw [matchingAmplitude, mul_left_comm, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ s),
    ← mul_div_assoc, ← mul_div_assoc, mul_one,
    div_self (by positivity : (s : ℝ) ≠ 0)]

theorem matchingAmplitude_mass (hc : 0 ≤ c) (hs : 0 < s) (d : ℕ) :
    s * matchingAmplitude c s d ≤ c := by
  rw [matchingAmplitude_eq c hs d]
  exact mul_le_of_le_one_right hc (min_le_right _ _)

theorem matchingAmplitude_scale (hc : 0 ≤ c) (s : ℕ) (hd : 0 < d) :
    matchingAmplitude c s d * √d ≤ c := by
  rw [matchingAmplitude, mul_assoc]
  refine mul_le_of_le_one_right hc ?_
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sqrt_nonneg _)).trans_eq
    (div_mul_cancel₀ _ (by positivity))

theorem matchingAmplitude_likelihood (hc : 0 < c) (hc' : c ≤ 1 / 32)
    (hs : 0 < s) (hd : 0 < d) :
    |matchingAmplitude c s d / (1 / 2)| ≤ 1 ∧
    |matchingAmplitude c s d / (1 / 2)| * √(8 * ((d : ℝ) + 1)) ≤ 1 / 2 := by
  have hp := matchingAmplitude_pos hc hs hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hx : √(8 * ((d : ℝ) + 1)) ≤ 4 * √d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity), mul_pow, sq_sqrt (by positivity)]
    linarith
  rw [abs_of_pos (by positivity)]
  constructor
  · nlinarith [matchingAmplitude_mass hc.le hs d]
  · refine (mul_le_mul_of_nonneg_left hx (by positivity :
        0 ≤ matchingAmplitude c s d / (1 / 2))).trans ?_
    nlinarith only [matchingAmplitude_scale hc.le s hd, hc']

theorem matchingAmplitude_sq (hc : 0 < c) (hc' : c ≤ 1)
    (hs : 0 < s) (hd : 0 < d) :
    (s * matchingAmplitude c s d) ^ 2 * ((d : ℝ) + 1) ≤ 2 * (s * √d) := by
  let z := (s : ℝ) * matchingAmplitude c s d
  have hz : 0 ≤ z := mul_nonneg (by positivity) (matchingAmplitude_pos hc hs hd).le
  have hu : z ≤ 1 := (matchingAmplitude_mass hc.le hs d).trans hc'
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hw : z * √d ≤ s := by
    unfold z
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity) ((matchingAmplitude_scale hc.le s hd).trans hc')
  calc
    _ ≤ z ^ 2 * (2 * d) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg z)
    _ = 2 * ((z * √d) * (z * √d)) := by
      rw [← sq, mul_pow z (√d), sq_sqrt (by positivity)]
      ring
    _ ≤ _ := by gcongr; exact mul_le_of_le_one_left (sqrt_nonneg _) hu

theorem matchingAmplitude_ratio {n N : ℕ} (hc : 0 < c) (hc' : c ≤ 1)
    (hs : 0 < s) (hd : 0 < d) (hn : 2 ≤ n) (hN : n ≤ N) :
    s * matchingAmplitude c s d * (√(((d : ℝ) + 1) * N) / (N - 1)) ≤
      √(8 * (s * √d / n)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (n : ℝ) ≤ N := by exact_mod_cast hN
  have hn₀ : (0 : ℝ) < n := by linarith
  have hN₀ : (0 : ℝ) < N - 1 := by linarith
  have hnN : (N : ℝ) * n ≤ 4 * (N - 1 : ℝ) ^ 2 := by
    have hdim : (2 : ℝ) ≤ N := hn'.trans hN'
    nlinarith [mul_le_mul_of_nonneg_left hN' (by positivity : (0 : ℝ) ≤ N)]
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [mul_pow, div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hn₀]
  calc
    _ = (s * matchingAmplitude c s d) ^ 2 * ((d : ℝ) + 1) * (N * (n : ℝ)) := by ring
    _ ≤ (2 * (s * √d)) * (4 * (N - 1 : ℝ) ^ 2) :=
      mul_le_mul (matchingAmplitude_sq hc hc' hs hd) hnN (by positivity) (by positivity)
    _ = _ := by ring

end TMO
