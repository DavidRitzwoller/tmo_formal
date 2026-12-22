/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.PairSymmetries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transported probability bound on a null pair
-/

@[expose] public section
open MeasureTheory ELU Real Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} {η δ r : ℝ} (M : Model b n d s)

theorem Model.Ψ_le_H (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (i j k l : Fin n)
    (ha : (pairBlock A i j k l).PosSemidef) :
    |M.Ψ A δ i j k l| ≤ M.H δ (ψ A i j) (A i j / ψ A i j) :=
  abs_weightedGramCov_le_tail ha M.θ δ
    ⟨i, by simp [pairRows]⟩ ⟨j, by simp [pairRows]⟩
    ⟨k, by simp [pairRows]⟩ ⟨l, by simp [pairRows]⟩

/-- The same envelope applies at any marginal covariance in the
entrywise neighborhood of the identity. -/
theorem Model.null_block_mass (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) (hr : r ≤ b.clipRadius)
    {u v c : ℝ} (hu : |u - 1| ≤ M.D + r) (hv : |v - 1| ≤ M.D + r) (hc : |c| ≤ M.D + r) :
    M.H δ √(u * v) (c / √(u * v)) ≤
      3 * exp 1 ^ 2 * M.V ^ η * exp (32 * M.level * r) := by
  have hd : M.D + r ≤ 1 / 4 := by
    have hu' : b.clipRadius ≤ 1 / 128 := min_le_right _ _
    linarith only [h.centering, hr, hu']
  have ht := gram_tail_entry_growth M.θ δ hu hv hc hd h.log
  have hb := M.reference_mass h.toCorrectionRegime h1 hδ
  have hq := exp_le_exp.mpr h.toCorrectionRegime.local_bound
  have hx := M.target_pos
  refine ht.trans ((mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans ?_)
  rw [show 32 * (M.D + r) * quadraticLevel d (log M.V⁻¹) =
    32 * M.D * M.level + 32 * M.level * r by unfold level; ring, exp_add]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hq (exp_pos _).le) (by positivity)).trans_eq ?_
  ring

theorem Model.null_block_Ψ (h : VarianceRegime M) (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η)
    (i j k l : Fin n) (hn : M.units.mat i j = 0) (Y : Data n d)
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : (pairBlock A i j k l).PosSemidef)
    (hd : ∀ a u : pairRows i j k l,
      |A a u - M.centeredCov a u| ≤ M.blockDelta i j k l Y) :
    |M.Ψ A δ i j k l| ≤ 3 * exp 1 ^ 2 * M.V ^ η *
      exp (32 * M.level * M.blockDelta i j k l Y) := by
  have he (a u : pairRows i j k l) : |A a u - M.units.mat a u| ≤
      M.D + M.blockDelta i j k l Y := by
    rw [add_comm]
    exact (abs_sub_le _ (M.centeredCov a u) _).trans (add_le_add (hd a u) (M.centered_error a u))
  let a : pairRows i j k l := ⟨i, by simp [pairRows]⟩
  let u : pairRows i j k l := ⟨j, by simp [pairRows]⟩
  refine (M.Ψ_le_H A δ i j k l ha).trans (M.null_block_mass h h1 hδ
    (M.blockDelta_le i j k l Y) ?_ ?_ ?_)
  · simpa only [a, M.units.diagonal] using he a a
  · simpa only [u, M.units.diagonal] using he u u
  · simpa only [a, u, hn, sub_zero] using he a u

theorem Model.null_clippedChange (h : VarianceRegime M) (h1 : η ≤ 1)
    (hδ : δ ∈ M.thresholds η) (i j k l : Fin n) (hn : M.units.mat i j = 0) (Y : Data n d) :
    |M.clippedChange δ i j k l Y| ≤
      6 * exp 1 ^ 2 * M.V ^ η * exp (32 * M.level * M.blockDelta i j k l Y) := by
  have ht := M.null_block_Ψ h h1 hδ i j k l hn Y
  have hb := ht _ (M.clipped_posDef h Y i j k l).posSemidef (M.le_blockDelta i j k l Y)
  have he := ht M.centeredCov (M.centered_psd.submatrix _) (fun _ _ ↦ by
    rw [sub_self, abs_zero]; exact M.blockDelta_nonneg _ _ _ _ _)
  exact (abs_sub _ _).trans ((add_le_add hb he).trans_eq (by ring))

end TMO
