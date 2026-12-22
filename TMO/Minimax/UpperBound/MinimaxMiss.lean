/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.UpperBound.MinimaxScale
public import TMO.Shared.Covariance.CenteredBounds
public import ELU.Algebra.FiniteSums.SparseWeights
public import ELU.Algebra.FiniteSums.RowAggregation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Gaussian miss term in the endpoint bias

Keep the signed correlation in the exact bias decomposition. Bound
a weak edge by its size and a strong edge by the Gaussian tail.
A diagonal entry has unit size and an exponentially small miss probability.
-/

@[expose] public section
open Real ELU MeasureTheory Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η : ℝ} (M : Model b n d s)

noncomputable def Model.miss (δ : ℝ) (i k : Fin n) : ℝ :=
  M.units.mat i k * (1 - gaussianTail δ (M.units.mat i k)
    (M.v₀ * (1 + M.units.mat i k ^ 2)))

/-- The exact decomposition `eq: constrained exact B decomposition`. -/
theorem Model.B_miss (δ : ℝ) :
    M.B δ / M.V + gaussianTail δ 0 M.v₀ =
      -(∑ i, ∑ k, M.miss δ i k) / ((n : ℝ) ^ 2 * M.V) := by
  have h (i k : Fin n) : M.units.mat i k * (M.Q i k δ - 1) =
      -(M.miss δ i k) - M.units.mat i k * gaussianTail δ 0 M.v₀ := by
    unfold Model.Q Model.miss
    ring
  have he : M.B δ = -(∑ i, ∑ k, M.miss δ i k) / (n : ℝ) ^ 2 -
      M.V * gaussianTail δ 0 M.v₀ := by
    simp only [Model.B,h, sum_sub_distrib, sum_neg_distrib, ← sum_mul, Model.V]
    ring
  rw [he, sub_div, mul_div_cancel_left₀ _ M.target_pos.ne', sub_add_cancel, div_div]

theorem Model.miss_abs_le (δ : ℝ) (i k : Fin n) : |M.miss δ i k| ≤ |M.units.mat i k| := by
  rw [miss, abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  unfold gaussianTail
  rw [abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)]
  exact sub_le_self _ measureReal_nonneg

/-- The crude bound `eq: constrained endpoint crude bound`. -/
theorem Model.miss_crude (δ : ℝ) :
    |M.B δ / M.V + gaussianTail δ 0 M.v₀| ≤ b.C := by
  have hh := abs_double_sum_le_of_rows (M.miss δ) (fun i ↦
    (sum_le_sum fun k _ ↦ M.miss_abs_le δ i k).trans (M.row_bound i))
  rw [Fintype.card_fin] at hh
  rw [M.B_miss, abs_div, abs_neg, abs_of_pos (mul_pos (sq_pos_of_pos M.n_pos) M.target_pos)]
  rw [div_le_iff₀ (mul_pos (sq_pos_of_pos M.n_pos) M.target_pos)]
  exact hh.trans_eq (by ring)

/-- A uniform upper bound on the Gaussian variance for every pair. -/
theorem Model.miss_variance (hd : 0 < d) (i k : Fin n) :
    M.v₀ * (1 + M.units.mat i k ^ 2) ≤ (2 * b.C) ^ 2 / d := by
  have hw : M.units.mat i k ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (M.units.abs_le i k) 2
  calc
    _ ≤ (b.C ^ 2 / d) * 4 :=
      mul_le_mul (M.v₀_bounds hd).2 (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

/-- The weak and strong edge bounds from
`eq: constrained per edge false negative mass`. -/
theorem Model.miss_edge (h : MinimaxScale M η) (i k : Fin n) :
    |M.miss (M.endpoint η) i k| ≤ 2 * M.endpoint η + 8 * b.C / √d := by
  have hc := b.upper
  have hd := h.outcomes
  have hx := gaussianReal_miss_mass (by positivity) (M.miss_variance hd i k) h.lower
    (M.units.mat i k)
  rw [miss, abs_mul, gaussianTail, abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)]
  rw [sqrt_div (by positivity), sqrt_sq (by positivity)] at hx
  exact hx.trans_eq (by ring)

/-- The diagonal tail from `eq: constrained diagonal false negative mass`. -/
theorem Model.miss_diagonal (h : MinimaxScale M η) (i : Fin n) :
    |M.miss (M.endpoint η) i i| ≤ 2 * exp (-d / (32 * b.C ^ 2)) := by
  have hc := b.upper
  have hd := h.outcomes
  have hv := M.miss_variance hd i i
  rw [M.units.diagonal] at hv
  rw [miss, M.units.diagonal, one_mul, gaussianTail,
    abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)]
  refine (gaussianReal_miss (by positivity) hv
    (by rw [abs_one]; exact h.diagonal : 2 * M.endpoint η ≤ |(1 : ℝ)|)).trans_eq ?_
  congr 2
  field_simp
  ring

end TMO
