/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Rectangles.PairIncrement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A mixed difference for two pairs of Gaussian rows
-/

@[expose] public section
open Matrix Real MeasureTheory Finset
open ELU
namespace TMO

variable {D : Type*} [Fintype D] {E F : Set (D → Fin 2 → ℝ)}
  {A B A' B' R S T U : PairMatrix} {a t e m : ℝ}

noncomputable def pairRectangle (A B A' B' R S T U : PairMatrix)
    (E F : Set (D → Fin 2 → ℝ)) :=
  pairedEventCov A' B' R E F - pairedEventCov A' B S E F -
    (pairedEventCov A B' T E F - pairedEventCov A B U E F)

noncomputable def entryRectangles (R S T U : PairMatrix) (E F : Set (D → Fin 2 → ℝ)) :=
  ∑ k : Fin 2 × Fin 2, entryRectangle E F k (R k.1 k.2) (S k.1 k.2) (T k.1 k.2) (U k.1 k.2)

theorem pairRectangle_split (A B A' B' R S T U : PairMatrix) (E F : Set (D → Fin 2 → ℝ)) :
    pairRectangle A B A' B' R S T U E F - entryRectangles R S T U E F =
      marginalRectangle A B A' B' R S T E F +
      (pairIncrement A B R S E F - pairIncrement A B T U E F) := by
  unfold pairRectangle entryRectangles entryRectangle entryCov marginalRectangle pairIncrement
    crossPiece
  simp only [sum_sub_distrib]
  ring

noncomputable def pairRectangleBound (a t : ℝ) (d : ℕ) (m e : ℝ) (U : PairMatrix) :=
  let u := noiseSize d 2 (e / a) 1
  let r := crossSize U + 4 * e
  3 * (marginalRemainderConstant a * r ^ 2 * u ^ 2) +
    2 * (2 * crossConstant a t * r * (8 * e) * u) +
    2 * pairIncrementBound a t d m e U

theorem PairBase.rectangle (b : PairBase A B U a) (s : PairScale a t e)
    (h : NearCross U R e) (g : NearCross U S e) (k : NearCross U T e)
    (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : RowSignInvariant E) (hf : RowSignInvariant F)
    (hp : 0 ≤ m) (hi : ∀ i j, |(1 : PairMatrix) i j - A i j| ≤ m)
    (hj : ∀ i j, |(1 : PairMatrix) i j - B i j| ≤ m)
    (hh : A'.IsHermitian) (hk : B'.IsHermitian)
    (hx : ∀ i j, |A' i j - A i j| ≤ e) (hy : ∀ i j, |B' i j - B i j| ≤ e) :
    |pairRectangle A B A' B' R S T U E F - entryRectangles R S T U E F| ≤
      pairRectangleBound a t (Fintype.card D) m e U := by
  have h0 := crossSize_nonneg U
  have h1 := s.nonneg
  have hmarg := marginalRectangle_bound (b.corner s h) (b.corner s g) (b.corner s k)
    s.pos (by positivity) s.ray (by positivity) (h.difference g) (h.difference k)
    hm hn he.even hf.even hh hk s.nonneg hx hy (s.ratio (by linarith [s.small, s.pos]))
  have h2 := b.increment s h g hm hn he hf hp hi hj
  have h3 := b.increment s k (nearCross_self U s.nonneg) hm hn he hf hp hi hj
  dsimp only [Fintype.card_fin] at hmarg
  rw [pairRectangle_split]
  exact (abs_add_le _ _).trans (add_le_add hmarg
    ((abs_sub _ _).trans ((add_le_add h2 h3).trans_eq (two_mul _).symm)))

end TMO
