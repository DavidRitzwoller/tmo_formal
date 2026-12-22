/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.CenteredContribution
public import ELU.Probability.Gaussian.Arrays.GaussianArrayParameter
public import ELU.Probability.Distributions.EventCovarianceRange
public import ELU.Probability.Moments.BlockMoments
import Mathlib.Tactic.Linarith

/-!
# Clipping the feasible spatial covariance

We require positive definiteness only on principal blocks formed from
two pairs. No global positive definiteness of the clipped matrix is used.
-/

@[expose] public section
open MeasureTheory ELU Real Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- A common small cutoff for all blocks. -/
noncomputable def Bounds.clipRadius (b : Bounds) : ℝ := min (b.c / 64) (1 / 128)

theorem Bounds.clipRadius_pos (b : Bounds) : 0 < b.clipRadius :=
  lt_min (div_pos b.lower (by norm_num)) (by norm_num)

/-- Display `eq: clipped feasible covariance array`. -/
noncomputable def Model.clippedCov (Y : Data n d) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ M.centeredCov i k + clipIncrement b.clipRadius (M.entryChange i k Y)

theorem Model.clipped_diff (Y : Data n d) (i k : Fin n) :
    M.clippedCov Y i k - M.centeredCov i k = clipIncrement b.clipRadius (M.entryChange i k Y) := by
  simp [clippedCov]

theorem Model.clipped_abs (Y : Data n d) (i k : Fin n) :
    |M.clippedCov Y i k - M.centeredCov i k| ≤ b.clipRadius := by
  rw [M.clipped_diff]
  exact abs_clipIncrement_le b.clipRadius_pos.le _

theorem Model.measurable_clippedCov (i k : Fin n) :
    Measurable (fun Y ↦ M.clippedCov Y i k) :=
  measurable_const.add ((measurable_clipIncrement b.clipRadius).comp
    (((M.measurable_projectedCov i k).comp measurable_primary).sub measurable_const))

theorem Model.clipped_hermitian (Y : Data n d) : (M.clippedCov Y).IsHermitian := by
  have hs (i j : Fin n) : M.projectedCov (primary Y) j i = M.projectedCov (primary Y) i j :=
    (M.projected_psd _).1.apply i j
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp only [transpose_apply, clippedCov, Matrix.of_apply, entryChange, hs i j,
    M.centered_symm j i]

/-- The lower bound holds along the whole line segment used to compare events. -/
theorem Model.clipped_path_lower (h : VarianceRegime M) (Y : Data n d)
    (i j k l : Fin n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : pairRows i j k l → ℝ) :
    b.c / 4 * (∑ a, x a ^ 2) ≤ ∑ a, ∑ u, x a *
      pairBlock ((1 - t) • M.centeredCov + t • M.clippedCov Y) i j k l a u * x u := by
  have hb (a u : pairRows i j k l) :
      |pairBlock ((1 - t) • M.centeredCov + t • M.clippedCov Y) i j k l a u -
        pairBlock M.centeredCov i j k l a u| ≤ b.clipRadius := by
    simp only [pairBlock, submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show ∀ v w : ℝ, (1 - t) * v + t * w - v = t * (w - v) by intros; ring,
      abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (M.clipped_abs Y _ _)
  refine le_trans ?_ (quadratic_lower_perturbation (M.pairBlock_centered_lower h i j k l)
    b.clipRadius_pos.le hb x)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hs : (Fintype.card (pairRows i j k l) : ℝ) ≤ 4 := by
    rw [Fintype.card_coe]
    exact_mod_cast pairRows_card i j k l
  have hc : b.clipRadius ≤ b.c / 64 := min_le_left _ _
  linarith only [b.lower, hc, mul_le_mul_of_nonneg_right hs b.clipRadius_pos.le]

theorem Model.clipped_posDef (h : VarianceRegime M) (Y : Data n d) (i j k l : Fin n) :
    (pairBlock (M.clippedCov Y) i j k l).PosDef := by
  apply posDef_of_quadratic_lower ((M.clipped_hermitian Y).submatrix _)
    (div_pos b.lower (by norm_num : (0 : ℝ) < 4))
  simpa only [sub_self, zero_smul, one_smul, zero_add] using
    M.clipped_path_lower h Y i j k l (t := 1) ⟨zero_le_one, le_rfl⟩

theorem Model.measurable_clipped_Ψ (h : VarianceRegime M) (δ : ℝ) (i j k l : Fin n) :
    Measurable (fun Y ↦ M.Ψ (M.clippedCov Y) δ i j k l) :=
  measurable_weightedGramCov (A := fun Y ↦ pairBlock (M.clippedCov Y) i j k l)
    (fun a u ↦ M.measurable_clippedCov a u) (fun Y ↦ (M.clipped_posDef h Y i j k l).posSemidef)
    M.θ δ _ _ _ _

theorem Model.abs_Ψ_sub (A B : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (i j k l : Fin n) :
    |M.Ψ A δ i j k l - M.Ψ B δ i j k l| ≤ 1 :=
  weightedGramCov_sub_le_one _ _ _ _ _ _ _ _

end TMO
