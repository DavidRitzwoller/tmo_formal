/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.SupportedPairs.FourRowBlock
public import TMO.Shared.Covariance.OracleParameters
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.CrossEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local covariance bounds for four distinct rows
-/

@[expose] public section
open ELU Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {i j k l : Fin n}

theorem Model.clipped_left_change (i j k l : Fin n) (Y : Data n d) (u v : Fin 2) :
    |pairMargin (M.clippedCov Y) i j u v - pairMargin M.centeredCov i j u v| ≤
      M.blockDelta i j k l Y := by
  have ht := M.le_blockDelta i j k l Y
    (fourLabels i j k l (.inl u)) (fourLabels i j k l (.inl v))
  rw [(fourLabels_val i j k l).1, (fourLabels_val i j k l).1] at ht
  exact ht

theorem Model.clipped_right_change (i j k l : Fin n) (Y : Data n d) (u v : Fin 2) :
    |pairMargin (M.clippedCov Y) k l u v - pairMargin M.centeredCov k l u v| ≤
      M.blockDelta i j k l Y := by
  have ht := M.le_blockDelta i j k l Y
    (fourLabels i j k l (.inr u)) (fourLabels i j k l (.inr v))
  rw [(fourLabels_val i j k l).2, (fourLabels_val i j k l).2] at ht
  exact ht

theorem Model.clipped_cross_change (i j k l : Fin n) (Y : Data n d) (u v : Fin 2) :
    |pairCross (M.clippedCov Y) i j k l u v - pairCross M.centeredCov i j k l u v| ≤
      M.blockDelta i j k l Y := by
  have ht := M.le_blockDelta i j k l Y
    (fourLabels i j k l (.inl u)) (fourLabels i j k l (.inr v))
  rw [(fourLabels_val i j k l).1, (fourLabels_val i j k l).2] at ht
  exact ht

theorem Model.centered_abs_two (h : VarianceRegime M) (i j : Fin n) :
    |M.centeredCov i j| ≤ 2 := by
  have ht := abs_sub_le (M.centeredCov i j) (M.units.mat i j) 0
  rw [sub_zero, sub_zero] at ht
  linarith only [ht, M.centered_error i j,
    show (2 * b.C + 1) * M.V ≤ 1 / 8 from h.centering, M.units.abs_le i j]

theorem Model.clipped_cross_two (h : VarianceRegime M) (Y : Data n d) (i j : Fin n) :
    |M.clippedCov Y i j| ≤ 2 := by
  have ht := abs_sub_le (M.clippedCov Y i j) (M.centeredCov i j) 0
  have hu := abs_sub_le (M.centeredCov i j) (M.units.mat i j) 0
  simp only [sub_zero] at ht hu
  have hv := (M.clipped_abs Y i j).trans (min_le_right (b.c / 64) (1 / 128))
  linarith only [ht, hu, hv, M.centered_error i j,
    show (2 * b.C + 1) * M.V ≤ 1 / 8 from h.centering, M.units.abs_le i j]

/-- The two margins are clipped. The cross block may be either endpoint. -/
theorem Model.clipped_four_domain (h : VarianceRegime M) (hd : fourDistinct i j k l)
    (Y : Data n d) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hr : ∀ u v, |R u v - pairCross M.centeredCov i j k l u v| ≤ M.blockDelta i j k l Y)
    (hb : ∀ u v, |R u v| ≤ 2) :
    CrossDomain (pairMargin (M.clippedCov Y) i j) (pairMargin (M.clippedCov Y) k l)
      R (b.c / 4) (1 + b.c / 256) := by
  have hc := b.lower
  have ht := (M.blockDelta_le i j k l Y).trans (min_le_left (b.c / 64) (1 / 128))
  have hp : SpectralLower (pairedCov (pairMargin (M.clippedCov Y) i j)
      (pairMargin (M.clippedCov Y) k l) R) (b.c / 4) := by
    refine (M.centered_four_lower h hd).perturb
      (pairedCov_hermitian ((M.clipped_hermitian Y).submatrix _)
        ((M.clipped_hermitian Y).submatrix _) R) (M.blockDelta_nonneg i j k l Y) ?_ ?_
    · rintro (u|u) (v|v)
      · exact M.clipped_left_change i j k l Y u v
      · exact hr u v
      · exact hr v u
      · exact M.clipped_right_change i j k l Y u v
    · norm_num
      linarith
  apply hp.crossDomain (by linarith) (by norm_num) hb
  norm_num
  linarith

end TMO
