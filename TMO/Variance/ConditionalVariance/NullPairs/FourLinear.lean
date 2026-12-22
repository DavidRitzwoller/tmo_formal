/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.NullPairs.NullPairGeometry
public import TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.TripleLinear
public import TMO.Variance.ConditionalVariance.SupportedPairs.SupportedCrossRate
public import ELU.Algebra.FiniteSums.QuadIntegral
public import ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalScore
import Mathlib.Tactic.Ring

/-!
# The four-row linear term on the unrestricted set

An equal-label cross entry carries zero weight. Each remaining term
depends on at most three labels outside the residual product. This
gives the two cancellations in the fourth covariance class.
-/

@[expose] public section
open ELU Real MeasureTheory Matrix Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

abbrev CrossPosition := Fin 2 × Fin 2

noncomputable def Model.leftWeight (δ : ℝ) (p : CrossPosition) (t : Fin 2) : Fin n → Fin n → ℝ :=
  offWeight fun u v ↦ singleLeftWeight (b.c / 2) (M.pairEvent δ) (M.pairEvent δ)
    p.1 p.2 (M.centeredCov u v) t

noncomputable def Model.rightWeight (δ : ℝ) (p : CrossPosition) (t : Fin 2) : Fin n → Fin n → ℝ :=
  offWeight fun u v ↦ singleRightWeight (b.c / 2) (M.pairEvent δ) (M.pairEvent δ)
    p.1 p.2 (M.centeredCov u v) t

/-- The two diagonal sums for one cross position. -/
noncomputable def Model.fourPiece (δ : ℝ) (i j k l : Fin n) (Y : Data n d)
    (p : CrossPosition) : ℝ :=
  (∑ t, M.rowIncrement (![i,j] t) Y * M.leftWeight δ p t (![i,j] p.1) (![k,l] p.2)) +
    ∑ t, M.rowIncrement (![k,l] t) Y * M.rightWeight δ p t (![i,j] p.1) (![k,l] p.2)

noncomputable def Model.fourLinear (δ : ℝ) (i j k l : Fin n) (Y : Data n d) : ℝ :=
  ∑ p, M.fourPiece δ i j k l Y p

theorem Model.fourPiece_eq (δ : ℝ) {i j k l : Fin n} (hd : fourDistinct i j k l)
    (Y : Data n d) (p : CrossPosition) :
    M.fourPiece δ i j k l Y p =
      singleCrossScore (b.c / 2) (M.pairEvent δ) (M.pairEvent δ) p.1 p.2
        (pairCross M.centeredCov i j k l p.1 p.2)
        (pairMargin (M.clippedCov Y) i j - pairMargin M.centeredCov i j)
        (pairMargin (M.clippedCov Y) k l - pairMargin M.centeredCov k l) := by
  simp only [fourPiece, leftWeight, rightWeight, offWeight,
    ite_eq_right (four_cross_ne hd p.1 p.2), singleCrossScore, rowIncrement, pairCross,
    pairMargin, submatrix_apply, Matrix.sub_apply]

theorem Model.fourPiece_moments (δ : ℝ) (i j k l : Fin n) (p : CrossPosition) :
    AllMoments M.P (fun Y ↦ M.fourPiece δ i j k l Y p) := by
  unfold fourPiece
  apply AllMoments.add
  · exact allMoments_sum _ fun t _ ↦ (M.rowIncrement_moments _).mul_const _
  · exact allMoments_sum _ fun t _ ↦ (M.rowIncrement_moments _).mul_const _

theorem Model.integrable_fourLinear (δ : ℝ) (i j k l : Fin n) :
    Integrable (fun Y ↦ primaryFourth i j k l Y * M.fourLinear δ i j k l Y) M.P :=
  ((M.primaryFourth_moments i j k l).mul (allMoments_sum _
    (fun p _ ↦ M.fourPiece_moments δ i j k l p))).integrable

theorem Model.fourPiece_cancel (δ : ℝ) (Y : Data n d) (p : CrossPosition) :
    quadAverage (fun i j k l ↦ primaryFourth i j k l Y * M.fourPiece δ i j k l Y p) = 0 := by
  have hz : ∑ i, primary Y i = 0 := sum_center (Y 0)
  let f (i j v : Fin n) := ∑ t, M.rowIncrement (![i,j] t) Y * M.leftWeight δ p t (![i,j] p.1) v
  let g (u k l : Fin n) := ∑ t, M.rowIncrement (![k,l] t) Y * M.rightWeight δ p t u (![k,l] p.2)
  simp only [fourPiece, mul_add, quadAverage_add]
  exact (congrArg₂ (· + ·) (quadAverage_free_right hz p.2 f)
    (quadAverage_free_left hz p.1 g)).trans (add_zero _)

theorem Model.fourLinear_cancel (δ : ℝ) (Y : Data n d) :
    quadAverage (fun i j k l ↦ primaryFourth i j k l Y * M.fourLinear δ i j k l Y) = 0 := by
  simp only [fourLinear, Finset.mul_sum, quadAverage_sum, M.fourPiece_cancel, sum_const_zero]

noncomputable def Model.fourEffect (δ : ℝ) (i j k l : Fin n) : ℝ :=
  ∫ Y, primaryFourth i j k l Y * M.fourLinear δ i j k l Y ∂M.P

theorem Model.fourEffect_cancel (δ : ℝ) : quadAverage (M.fourEffect δ) = 0 :=
  quadAverage_integral_zero (M.integrable_fourLinear δ)
    (.of_forall (fun Y ↦ M.fourLinear_cancel δ Y))

end TMO
