/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedLower
public import TMO.Regret.FeasibleTransfer.FourRows.Margins.MarginalCorner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Neighborhood of a covariance block for two pairs
-/

@[expose] public section
open Matrix
open ELU
namespace TMO

/-- Common noise variance, cross ray extension and entrywise displacement. -/
structure PairScale (a t e : ℝ) : Prop where
  pos : 0 < a
  ray : 1 < t
  room : 8 * (t - 1) < a
  nonneg : 0 ≤ e
  small : e ≤ a / 16

abbrev PairMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- Initial lower bound and distance of the cross correlations from the endpoints. -/
structure PairBase (A B U : PairMatrix) (a : ℝ) : Prop where
  lower : SpectralLower (pairedCov A B U) (4 * a)
  entry : ∀ i j, |U i j| ≤ 1 - 4 * a

/-- Entrywise neighborhood of the original cross block. -/
def NearCross (U R : PairMatrix) (e : ℝ) := ∀ i j, |R i j - U i j| ≤ e

variable {a t e m : ℝ} {A B U R S : PairMatrix}

theorem PairScale.ratio (h : PairScale a t e) (hm : m ≤ a / 4) :
    Fintype.card (Fin 2) * (m / a) ≤ (3 / 4 : ℝ) := by
  rw [← mul_div_assoc, div_le_iff₀ h.pos]
  norm_num
  linarith [h.pos]

theorem PairScale.enlarge (h : PairScale a t e) :
    (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) * ((t - 1) * 2) < a := by
  norm_num
  linarith [h.room]

theorem nearCross_self (U : PairMatrix) (he : 0 ≤ e) : NearCross U U e :=
  fun _ _ ↦ by simpa using he

theorem NearCross.abs (h : NearCross U R e) (i j : Fin 2) : |R i j| ≤ |U i j| + e := by
  simpa using (abs_add_le (R i j - U i j) (U i j)).trans
    (add_le_add (h i j) le_rfl) |>.trans_eq (add_comm e _)

theorem NearCross.dist (h : NearCross U R e) (g : NearCross U S e) (i j : Fin 2) :
    |R i j - S i j| ≤ 2 * e := by
  have h1 := abs_sub_le (R i j) (U i j) (S i j)
  rw [abs_sub_comm (U i j)] at h1
  exact h1.trans ((add_le_add (h i j) (g i j)).trans_eq (two_mul _).symm)

theorem nearCross_euclidean (h : NearCross U R e) :
    EuclideanBound (R - U) (4 * e) := by
  have h1 := crossSize_of_entry (R := R - U) h
  exact (crossSize_bound _).mono (crossSize_nonneg _) (by norm_num at h1; exact h1)

theorem NearCross.bound (h : NearCross U R e) :
    EuclideanBound R (crossSize U + 4 * e) := by
  have h1 := crossSize_of_entry (R := R - U) h
  norm_num at h1
  exact (crossSize_bound R).mono (crossSize_nonneg _)
    (crossSize_add_bound.trans (add_le_add le_rfl h1))

theorem NearCross.difference (h : NearCross U R e) (g : NearCross U S e) :
    EuclideanBound (R - S) (8 * e) := by
  rw [show (8 : ℝ) * e = 4 * (2 * e) by ring]
  exact nearCross_euclidean (h.dist g)

theorem PairBase.corner (b : PairBase A B U a) (s : PairScale a t e) (h : NearCross U R e) :
    MarginalCorner A B R a (crossSize U + 4 * e) t := by
  have hd : ∀ i j, |pairedCov A B R i j - pairedCov A B U i j| ≤ e := by
    rintro (i|i) (j|j)
    · simpa using s.nonneg
    · exact h i j
    · exact h j i
    · simpa using s.nonneg
  have hl : SpectralLower (pairedCov A B R) (2 * a) :=
    b.lower.perturb (pairedCov_hermitian b.lower.left.hermitian b.lower.right.hermitian R)
      s.nonneg hd (by norm_num; linarith [s.pos, s.small])
  refine TMO.SpectralLower.corner hl s.ray.le (by norm_num) (fun i j ↦ ?_) s.enlarge h.bound
  linarith [b.entry i j, h.abs i j, s.small, s.pos]

theorem PairBase.domain (b : PairBase A B U a) (s : PairScale a t e) (h : NearCross U R e) :
    CrossDomain A B R a t := by
  have hl := (b.corner s h).lower.mono (show a ≤ 2 * a by linarith [s.pos])
  refine hl.crossDomain s.ray.le (by norm_num) (fun i j ↦ ?_) s.enlarge
  linarith [b.entry i j, h.abs i j, s.small, s.pos]

theorem PairBase.identity (b : PairBase A B U a) (s : PairScale a t e) (h : NearCross U R e)
    (hp : 0 ≤ m) (hm : m ≤ a / 4) (hi : ∀ i j, |(1 : PairMatrix) i j - A i j| ≤ m)
    (hj : ∀ i j, |(1 : PairMatrix) i j - B i j| ≤ m) : CrossDomain 1 1 R a t := by
  have hd : ∀ i j, |pairedCov 1 1 R i j - pairedCov A B R i j| ≤ m := by
    rintro (i|i) (j|j)
    · exact hi i j
    · simpa using hp
    · simpa using hp
    · exact hj i j
  have hl : SpectralLower (pairedCov 1 1 R) a :=
    (b.corner s h).lower.perturb (pairedCov_hermitian isHermitian_one isHermitian_one R)
      hp hd (by norm_num; linarith)
  refine hl.crossDomain s.ray.le (by norm_num) (fun i j ↦ ?_) s.enlarge
  linarith [b.entry i j, h.abs i j, s.small, s.pos]

end TMO
