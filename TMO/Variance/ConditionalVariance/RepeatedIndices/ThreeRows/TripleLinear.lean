/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.ThreeRowBlock
public import ELU.Algebra.FiniteSums.TripleCancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cancellation of the first derivative in the three-row sum

Display `eq: repeated index null three row cancellation`. The change
at each row depends on the whole primary vector. Only the three
coefficients are fixed across triples.
-/

@[expose] public section
open MeasureTheory ELU Real Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

noncomputable def Model.tripleWeight (δ : ℝ) : Fin 3 → ℝ :=
  gramCovWeight M.θ δ 0 1 0 2

theorem Model.tripleWeight_bound (h : VarianceRegime M) (δ : ℝ) (a : Fin 3) :
    |M.tripleWeight δ a| ≤ 72 * √d := by
  have ht := gramCovWeight_bound M.θ δ 0 1 0 2 a
  rw [Fintype.card_fin, quadraticLevel, Nat.cast_mul, Nat.cast_ofNat, mul_one] at ht
  have hd : 1 ≤ √d := Real.one_le_sqrt.mpr (by exact_mod_cast h.outcomes)
  have hl : √((d : ℝ) * 3) ≤ 2 * √d := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; linarith⟩
  exact ht.trans (by linarith only [hd,hl])

noncomputable def Model.rowIncrement (i : Fin n) (Y : Data n d) : ℝ :=
  M.clippedCov Y i i - M.centeredCov i i

theorem Model.rowIncrement_moments (i : Fin n) : AllMoments M.P (M.rowIncrement i) := by
  have he : M.rowIncrement i = fun Y ↦ clipIncrement b.clipRadius (M.entryChange i i Y) :=
    funext fun Y ↦ M.clipped_diff Y i i
  rw [he]
  exact (M.allMoments_entryChange i i).clip _

noncomputable def Model.tripleLinear (δ : ℝ) (i j k : Fin n) (Y : Data n d) : ℝ :=
  M.rowIncrement i Y * M.tripleWeight δ 0 + M.rowIncrement j Y * M.tripleWeight δ 1 +
    M.rowIncrement k Y * M.tripleWeight δ 2

theorem Model.tripleLinear_bound (h : VarianceRegime M) (δ : ℝ) (i j k : Fin n)
    (Y : Data n d) :
    |M.tripleLinear δ i j k Y| ≤ 216 * √d * M.blockDelta i j i k Y := by
  have hx (u : Fin n) (hu : u ∈ pairRows i j i k) (a : Fin 3) :
      |M.rowIncrement u Y * M.tripleWeight δ a| ≤ M.blockDelta i j i k Y * (72 * √d) := by
    rw [abs_mul]
    exact mul_le_mul (M.le_blockDelta i j i k Y ⟨u,hu⟩ ⟨u,hu⟩)
      (M.tripleWeight_bound h δ a) (abs_nonneg _) (M.blockDelta_nonneg _ _ _ _ _)
  unfold tripleLinear
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    (hx i (by simp [pairRows]) 0) (hx j (by simp [pairRows]) 1)))
    (hx k (by simp [pairRows]) 2)).trans_eq ?_)
  ring

theorem Model.integrable_tripleLinear (δ : ℝ) (i j k : Fin n) :
    Integrable (fun Y ↦ primaryFourth i j i k Y * M.tripleLinear δ i j k Y) M.P :=
  ((M.primaryFourth_moments i j i k).mul
    ((((M.rowIncrement_moments i).mul_const (M.tripleWeight δ 0)).add
      ((M.rowIncrement_moments j).mul_const (M.tripleWeight δ 1))).add
      ((M.rowIncrement_moments k).mul_const (M.tripleWeight δ 2)))).integrable

theorem Model.tripleLinear_cancel (δ : ℝ) (Y : Data n d) :
    (∑ i, ∑ j, ∑ k, primaryFourth i j i k Y * M.tripleLinear δ i j k Y) = 0 :=
  sum_centered_triple (primary Y) (fun i ↦ M.rowIncrement i Y * M.tripleWeight δ 0)
    (fun j ↦ M.rowIncrement j Y * M.tripleWeight δ 1)
    (fun k ↦ M.rowIncrement k Y * M.tripleWeight δ 2) (sum_center (Y 0))

noncomputable def Model.tripleEffect (δ : ℝ) (i j k : Fin n) : ℝ :=
  ∫ Y, primaryFourth i j i k Y * M.tripleLinear δ i j k Y ∂M.P

theorem Model.tripleEffect_cancel (δ : ℝ) :
    (∑ i, ∑ j, ∑ k, M.tripleEffect δ i j k) = 0 := by
  have ht (i j : Fin n) : (∑ k, M.tripleEffect δ i j k) =
      ∫ Y, ∑ k, primaryFourth i j i k Y * M.tripleLinear δ i j k Y ∂M.P :=
    (integral_finsetSum _ fun k _ ↦ M.integrable_tripleLinear δ i j k).symm
  have hi (i j) := integrable_finsetSum univ fun k _ ↦ M.integrable_tripleLinear δ i j k
  have hj (i : Fin n) : (∑ j, ∑ k, M.tripleEffect δ i j k) =
      ∫ Y, ∑ j, ∑ k, primaryFourth i j i k Y * M.tripleLinear δ i j k Y ∂M.P := by
    simp_rw [ht]
    exact (integral_finsetSum _ fun j _ ↦ hi i j).symm
  simp_rw [hj]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  simp only [M.tripleLinear_cancel, integral_zero]

end TMO
