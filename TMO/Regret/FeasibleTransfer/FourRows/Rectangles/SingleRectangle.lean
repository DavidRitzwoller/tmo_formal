/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Rectangles.PairNeighborhood
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.SingleMarginChange
public import TMO.Regret.FeasibleTransfer.FourRows.Signs.EntrySigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Keeping one cross correlation in a rectangular increment
-/

@[expose] public section
open Matrix MeasureTheory
open ELU
namespace TMO

variable {D : Type*} [Fintype D] {E F : Set (D → Fin 2 → ℝ)} {a t e u x y z : ℝ}

/-- Covariance with one correlation and identity margins. -/
noncomputable def entryCov (E F : Set (D → Fin 2 → ℝ)) (k : Fin 2 × Fin 2) (x : ℝ) :=
  pairedEventCov 1 1 (Matrix.single k.1 k.2 x) E F

noncomputable def entryRectangle (E F : Set (D → Fin 2 → ℝ)) (k : Fin 2 × Fin 2)
    (x y z u : ℝ) :=
  entryCov E F k x - entryCov E F k y - (entryCov E F k z - entryCov E F k u)

theorem PairScale.single_domain (s : PairScale a t e) (hu : |u| ≤ 1 - 4 * a)
    (hx : |x - u| ≤ e) (k : Fin 2 × Fin 2) :
    CrossDomain 1 1 (Matrix.single k.1 k.2 x) a t := by
  have h : |x| ≤ 1 - a := by
    have h1 := abs_add_le (x - u) u
    rw [sub_add_cancel] at h1
    linarith [s.small, s.pos]
  refine ((paired_single_lower k.1 k.2 x).mono (by linarith : a ≤ 1 - |x|)).crossDomain
    s.ray.le (by norm_num) (fun i j ↦ ?_) s.enlarge
  rw [Matrix.single_apply]
  split
  · linarith [s.pos]
  · norm_num

theorem entryCov_change (s : PairScale a t e) (hu : |u| ≤ 1 - 4 * a)
    (hx : |x - u| ≤ e) (hy : |y - u| ≤ e) (k : Fin 2 × Fin 2)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : RowSignInvariant F) :
    |entryCov E F k x - entryCov E F k y| ≤ 12 * crossConstant a t * (|u| + e) * e := by
  have := centeredArrayLaw_probability D (1 : PairMatrix)
  have h := (s.single_domain hu hx k).single_change (s.single_domain hu hy k)
    s.pos s.ray hm hn hf.even measureReal_le_one measureReal_le_one
  have hd : |x - y| ≤ 2 * e := by
    have h1 := abs_sub_le x u y
    rw [abs_sub_comm u] at h1
    linarith
  have h2 : |y| + |x - y| ≤ 3 * (|u| + e) := by
    have h1 := abs_add_le (y - u) u
    rw [sub_add_cancel] at h1
    linarith [abs_nonneg u]
  rw [mul_one] at h
  have := crossConstant_nonneg a s.ray
  have := s.nonneg
  refine h.trans (le_trans ?_ (show 2 * crossConstant a t * (3 * (|u| + e)) * (2 * e) =
    12 * crossConstant a t * (|u| + e) * e by ring).le)
  gcongr

theorem entryRectangle_bound (s : PairScale a t e) (hu : |u| ≤ 1 - 4 * a)
    (hx : |x - u| ≤ e) (hy : |y - u| ≤ e) (hz : |z - u| ≤ e) (k : Fin 2 × Fin 2)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : RowSignInvariant F) :
    |entryRectangle E F k x y z u| ≤ 24 * crossConstant a t * (|u| + e) * e := by
  have h1 := entryCov_change s hu hx hy k hm hn hf
  have h2 := entryCov_change s hu hz (show |u - u| ≤ e by simpa using s.nonneg) k hm hn hf
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end TMO
