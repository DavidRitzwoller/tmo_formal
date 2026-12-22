/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.UpperBound.MinimaxMiss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Aggregation of the missed correlations

At most s off-diagonal entries per row can contribute. Keep the
exponential diagonal bound and the bound valid for all entries.
Then use the smaller of the sparse and absolute row sum bounds.
-/

@[expose] public section
open Real ELU MeasureTheory Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η : ℝ} (M : Model b n d s)

noncomputable def Model.edgeCost (η : ℝ) :=
  2 * M.endpoint η + 8 * b.C / √d

/-- Row form of `eq: constrained endpoint off diagonal diagonal decomposition`. -/
theorem Model.miss_row (h : MinimaxScale M η) (i : Fin n) :
    |∑ k, M.miss (M.endpoint η) i k| ≤
      s * M.edgeCost η + min (2 * exp (-d / (32 * b.C ^ 2))) (M.edgeCost η) := by
  have hc := b.upper
  have hp := h.lower
  have hb : 0 ≤ M.edgeCost η := by unfold edgeCost; positivity
  let f := M.miss (M.endpoint η) i
  have ho := sparse_two_level_row i (M.units.mat i) f (M.sparse i) hb
    (le_refl (0 : ℝ)) (fun k _ ↦ M.miss_edge h i k)
    (fun k _ hk ↦ by simp [f, miss, hk])
  rw [mul_zero, add_zero] at ho
  have he : ∑ k, f k = (∑ k, if i ≠ k then f k else 0) + f i := by
    have he' : f i = ∑ k, if i = k then f k else 0 := by simp
    conv => rhs; rhs; rw [he']
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    by_cases hik : i = k <;> simp [hik]
  change |∑ k, f k| ≤ _
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add ho (le_min (M.miss_diagonal h i) (M.miss_edge h i i)))

/-- The aggregate in `eq: constrained endpoint aggregation`. -/
theorem Model.miss_aggregate (h : MinimaxScale M η) :
    |M.B (M.endpoint η) / M.V + gaussianTail (M.endpoint η) 0 M.v₀| ≤
      (s * M.edgeCost η + min (2 * exp (-d / (32 * b.C ^ 2))) (M.edgeCost η)) /
        (n * M.V) := by
  have hn := M.n_pos
  have hv := M.target_pos
  rw [M.B_miss, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (n : ℝ) ^ 2 * M.V)]
  have ht := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s := univ) fun i _ ↦ M.miss_row h i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  exact (div_le_div_of_nonneg_right ht (by positivity :
    0 ≤ (n : ℝ) ^ 2 * M.V)).trans_eq (by field_simp)

theorem Model.miss_sparse (h : MinimaxScale M η) :
    |M.B (M.endpoint η) / M.V + gaussianTail (M.endpoint η) 0 M.v₀| ≤
      (32 * b.C / b.c) * √(log n) * (s / √d) := by
  have hc := b.upper
  have hl := b.lower
  have hn := M.n_pos
  have hd := h.outcomes
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast M.sparsity_pos
  have hu : 1 ≤ √(log n) := one_le_sqrt.mpr h.units
  have hp := h.lower
  have he : 0 ≤ M.edgeCost η := by unfold edgeCost; positivity
  have hC : b.c ≤ n * M.V := (div_le_iff₀' hn).mp M.target_bounds.1
  have hb : M.edgeCost η ≤ 16 * b.C * √(log n) / √d := by
    unfold edgeCost
    have ha : 8 * b.C / √d ≤ 8 * b.C * √(log n) / √d :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hu) (by positivity)
    exact (add_le_add (mul_le_mul_of_nonneg_left h.upper (by norm_num : (0 : ℝ) ≤ 2)) ha).trans_eq
      (by ring)
  refine (M.miss_aggregate h).trans ?_
  calc
    _ ≤ (s * M.edgeCost η + s * M.edgeCost η) / (n * M.V) :=
      div_le_div_of_nonneg_right (add_le_add_right
        ((min_le_right _ _).trans (le_mul_of_one_le_left he hs)) _) M.unitScale_pos.le
    _ ≤ (s * (16 * b.C * √(log n) / √d) + s * (16 * b.C * √(log n) / √d)) / b.c := by
      gcongr
    _ = _ := by ring

end TMO
