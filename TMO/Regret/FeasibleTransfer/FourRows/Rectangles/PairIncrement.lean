/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Signs.IdentityInteraction
public import TMO.Regret.FeasibleTransfer.FourRows.Rectangles.SingleRectangle
public import TMO.Regret.FeasibleTransfer.FourRows.Rectangles.MarginalCrossChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cross covariance changes after subtracting the individual entries
-/

@[expose] public section
open Matrix MeasureTheory Real Finset
open ELU
namespace TMO

variable {D : Type*} [Fintype D] {E F : Set (D → Fin 2 → ℝ)}
  {A B R S U : PairMatrix} {a t e m : ℝ}

/-- Error left after subtracting the four changes at identity margins. -/
noncomputable def pairIncrement (A B R S : PairMatrix) (E F : Set (D → Fin 2 → ℝ)) :=
  pairedEventCov A B R E F - pairedEventCov A B S E F -
    ∑ k, (pairedEventCov 1 1 (crossPiece R k) E F - pairedEventCov 1 1 (crossPiece S k) E F)

noncomputable def crossEnvelope (U : PairMatrix) (e : ℝ) : PairMatrix :=
  Matrix.of fun i j ↦ |U i j| + e

theorem NearCross.envelope (h : NearCross U R e) (i j : Fin 2) :
    |R i j| ≤ |crossEnvelope U e i j| :=
  (h.abs i j).trans (le_abs_self _)

theorem PairBase.increment_coarse (b : PairBase A B U a) (s : PairScale a t e)
    (h : NearCross U R e) (g : NearCross U S e)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : RowSignInvariant F) :
    |pairIncrement A B R S E F| ≤ 64 * crossConstant a t * (crossSize U + 4 * e) * e := by
  have := centeredArrayLaw_probability D A
  have := centeredArrayLaw_probability D B
  have h0 := crossSize_nonneg U
  have h1 := s.nonneg
  have h2 := crossConstant_nonneg a s.ray
  have h3 := (b.domain s h).change (b.domain s g) s.pos s.ray hm hn hf.even
    measureReal_le_one measureReal_le_one (by positivity) h.bound g.bound
    (by positivity) (h.difference g)
  let f := fun k ↦ pairedEventCov 1 1 (crossPiece R k) E F -
    pairedEventCov 1 1 (crossPiece S k) E F
  have h4 : |∑ k, f k| ≤ ∑ _k : Fin 2 × Fin 2,
      12 * crossConstant a t * (crossSize U + 4 * e) * e := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
    refine (entryCov_change s (b.entry k.1 k.2) (h k.1 k.2) (g k.1 k.2) k hm hn hf).trans ?_
    gcongr
    · exact crossSize_apply _ _ _
    · linarith
  norm_num [sum_const, card_univ] at h4
  exact (abs_sub _ _).trans ((add_le_add h3 h4).trans_eq (by ring))

theorem PairBase.increment_refined (b : PairBase A B U a) (s : PairScale a t e)
    (h : NearCross U R e) (g : NearCross U S e)
    (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : RowSignInvariant E) (hf : RowSignInvariant F)
    (hp : 0 ≤ m) (hs : m ≤ a / 4) (hi : ∀ i j, |(1 : PairMatrix) i j - A i j| ≤ m)
    (hj : ∀ i j, |(1 : PairMatrix) i j - B i j| ≤ m) :
    |pairIncrement A B R S E F| ≤
      128 * exp 1 * crossConstant a t * noiseSize (Fintype.card D) 2 (m / a) 1 *
        (crossSize U + 4 * e) * e +
      insertionConstant t⁻¹ * (8 * e) * crossInteraction (crossEnvelope U e) := by
  have := centeredArrayLaw_probability D (1 : PairMatrix)
  have h0 := crossSize_nonneg U
  have h1 := s.nonneg
  have hc := (b.corner s h).cross_change (b.corner s g) s.pos s.ray (by positivity)
    (by positivity) (h.difference g) hm hn he.even hf.even isHermitian_one isHermitian_one
    hp hi hj (s.ratio hs)
  have hd := identityInteraction_change (TMO.CrossDomain.ray (b.identity s h hp hs hi hj) s.pos)
    (TMO.CrossDomain.ray (b.identity s g hp hs hi hj) s.pos) s.ray h.envelope g.envelope
    (by positivity) (h.dist g) hm hn he hf measureReal_le_one measureReal_le_one
  rw [Fintype.card_fin] at hc
  unfold pairIncrement
  refine Eq.trans_le ?_ ((abs_sub _ _).trans ((add_le_add hd hc).trans_eq (by ring)))
  congr 1
  ring

/-- Coefficient for the original within-pair correlations. -/
noncomputable def pairMarginCost (a t : ℝ) (d : ℕ) (m : ℝ) :=
  128 * exp 1 * crossConstant a t * noiseSize d 2 (m / a) 1 + 256 * crossConstant a t * (m / a)

noncomputable def pairIncrementBound (a t : ℝ) (d : ℕ) (m e : ℝ) (U : PairMatrix) :=
  pairMarginCost a t d m * (crossSize U + 4 * e) * e +
    insertionConstant t⁻¹ * (8 * e) * crossInteraction (crossEnvelope U e)

theorem PairBase.increment (b : PairBase A B U a) (s : PairScale a t e)
    (h : NearCross U R e) (g : NearCross U S e)
    (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : RowSignInvariant E) (hf : RowSignInvariant F)
    (hp : 0 ≤ m) (hi : ∀ i j, |(1 : PairMatrix) i j - A i j| ≤ m)
    (hj : ∀ i j, |(1 : PairMatrix) i j - B i j| ≤ m) :
    |pairIncrement A B R S E F| ≤ pairIncrementBound a t (Fintype.card D) m e U := by
  have h0 := crossSize_nonneg U
  have h1 := s.nonneg
  have h2 := crossConstant_nonneg a s.ray
  have h3 := div_nonneg hp s.pos.le
  unfold pairIncrementBound pairMarginCost
  by_cases hs : m ≤ a / 4
  · refine (b.increment_refined s h g hm hn he hf hp hs hi hj).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)) h1)
      le_rfl
  have hx : 1 / 4 ≤ m / a := (le_div_iff₀ s.pos).mpr (by linarith)
  have hy := noiseSize_nonneg (Fintype.card D) 2 h3 (le_refl 1)
  have hz := crossInteraction_nonneg (crossEnvelope U e)
  have hv := insertionConstant_nonneg t⁻¹
  refine (b.increment_coarse s h g hm hn hf).trans (le_add_of_le_of_nonneg ?_ (by positivity))
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)) h1
  linarith only [mul_le_mul_of_nonneg_left hx h2]

end TMO
