/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.UpperBound.MinimaxAggregation
public import TMO.Minimax.LowerBound.MatchingModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Endpoint envelope over the model class

Bound the structural term by the smaller of the sparse and crude
bounds. Subtract the risk rate before taking the supremum over laws.
-/

@[expose] public section
open Filter ELU MeasureTheory Real Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η : ℝ} (M : Model b n d s)

noncomputable def Bounds.envelope (b : Bounds) := 32 * b.C / b.c + b.C

theorem Bounds.envelope_pos (b : Bounds) : 0 < b.envelope := by
  have := b.lower
  have := b.upper
  unfold Bounds.envelope
  positivity

/-- The root comparison in `eq: constrained endpoint envelope rate comparison`. -/
theorem Model.miss_envelope (h : MinimaxScale M η) :
    |M.B (M.endpoint η) / M.V + gaussianTail (M.endpoint η) 0 M.v₀| ≤
      b.envelope * √(log n) * min (s / √d) 1 := by
  have hc := b.upper
  have hl := b.lower
  have hu := one_le_sqrt.mpr h.units
  unfold Bounds.envelope
  rcases le_total (s / √d : ℝ) 1 with hs | hs
  · rw [min_eq_left hs]
    exact (M.miss_sparse h).trans (by gcongr; linarith)
  · rw [min_eq_right hs, mul_one]
    exact (M.miss_crude _).trans ((le_add_of_nonneg_left (by positivity :
      0 ≤ 32 * b.C / b.c)).trans (le_mul_of_one_le_right (by positivity) hu))

/-- The absolute value is taken before subtracting the risk term.
The upper comparison holds with subtraction coefficient one. -/
theorem Model.minimax_bias_envelope (h : MinimaxScale M η) :
    |M.B (M.endpoint η)| / M.V - M.riskRate η ≤
      b.envelope * √(log n) * min (s / √d) 1 := by
  let u := gaussianTail (M.endpoint η) 0 M.v₀
  have hu : 0 ≤ u := measureReal_nonneg
  have ht : u ≤ M.riskRate η := by
    refine h.null.trans ?_
    unfold Model.riskRate
    exact ((le_add_of_nonneg_right (sqrt_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (sqrt_nonneg _))
  rw [show |M.B (M.endpoint η)| / M.V = |M.B (M.endpoint η) / M.V| by
    rw [abs_div, abs_of_pos M.target_pos]]
  have htri := abs_sub_le (M.B (M.endpoint η) / M.V) (-u) 0
  rw [sub_zero, sub_neg_eq_add, sub_zero, abs_neg, abs_of_nonneg hu] at htri
  exact (sub_le_iff_le_add.mpr (htri.trans (add_le_add (M.miss_envelope h) ht)))

/-- Independent columns with identity unit covariance give an explicit
member of the full class for every admissible sparsity level. -/
theorem model_nonempty (hl : b.c ≤ 1) (hu : 1 ≤ b.C) (hs : 1 ≤ s) (hs' : s < n - 1) :
    Nonempty (Model b n d s) := by
  let U := Correlation.identity n hl hu
  let m : Fin (d + 1) → ℝ := 0
  refine ⟨⟨ELU.shiftedArrayLaw U.mat m, shiftedArrayLaw_gaussian U.psd m, m,
    shiftedArrayLaw_mean U.psd m, U, Correlation.identity _ hl hu,
    shiftedArrayLaw_cov U.psd m, hs, hs', ?_, ?_⟩⟩
  · intro i
    have he : {k ∈ (univ : Finset (Fin n)) | k ≠ i ∧ U.mat i k ≠ 0} = ∅ := by
      ext k
      simp [U, Correlation.identity, Matrix.one_apply, eq_comm]
    rw [he]
    simp
  · intro i
    have hn : 0 < n := by omega
    simp [U, Correlation.identity, Matrix.one_apply, abs_ite]
    field_simp
    linarith

/-- The supremum is over all laws at the given dimensions. -/
theorem minimax_envelope (hl : b.c ≤ 1) (hu : 1 ≤ b.C)
    (hs : 1 ≤ s) (hs' : s < n - 1)
    (h : ∀ M : Model b n d s, MinimaxScale M η) :
    sSup (Set.range fun M : Model b n d s ↦
      |M.B (M.endpoint η)| / M.V - M.riskRate η) ≤
      b.envelope * √(log n) * min (s / √d) 1 := by
  have := model_nonempty (d := d) hl hu hs hs'
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨M,rfl⟩
  exact M.minimax_bias_envelope (h M)

end TMO
