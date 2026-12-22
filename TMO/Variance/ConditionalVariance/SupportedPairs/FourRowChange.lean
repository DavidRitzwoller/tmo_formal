/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.SupportedPairs.FourRowBounds
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.MarginalEndpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four distinct rows with a supported pair

Use the two terms of the covariance comparison in
`eq: feasible class third contribution integral`. First move the
margins at the centered cross block, then move the cross block at
the clipped margins. The probability bound in both estimates is one.
-/

@[expose] public section
open ELU Real MeasureTheory Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s) {i j k l : Fin n}

noncomputable def Bounds.crossFactor (b : Bounds) : ℝ :=
  crossConstant (b.c / 4) (1 + b.c / 256)

theorem Bounds.crossFactor_nonneg (b : Bounds) : 0 ≤ b.crossFactor :=
  crossConstant_nonneg _ (by linarith [b.lower])

noncomputable def Bounds.marginFactor (b : Bounds) : ℝ :=
  marginalChangeConstant (b.c / 4) * (128 / b.c)

theorem Bounds.marginFactor_nonneg (b : Bounds) : 0 ≤ b.marginFactor :=
  mul_nonneg (marginalChangeConstant_nonneg _) (div_nonneg (by norm_num) b.lower.le)

/-- Coefficient of the linear power of the local perturbation. -/
noncomputable def Model.fourCoefficient (i j k l : Fin n) : ℝ :=
  let r := crossSize (pairCross M.centeredCov i j k l)
  8 * b.crossFactor * r + b.marginFactor * r ^ 2 * quadraticLevel (d * 2) 1

theorem Model.fourCoefficient_nonneg (i j k l : Fin n) : 0 ≤ M.fourCoefficient i j k l := by
  have := b.crossFactor_nonneg
  have := b.marginFactor_nonneg
  have := crossSize_nonneg (pairCross M.centeredCov i j k l)
  have := quadraticLevel_pos (d * 2) one_pos
  unfold fourCoefficient
  dsimp only
  positivity

theorem Model.clipped_cross_bound (h : VarianceRegime M) (hd : fourDistinct i j k l)
    (δ : ℝ) (Y : Data n d) :
    let A := pairMargin (M.clippedCov Y) i j
    let B := pairMargin (M.clippedCov Y) k l
    let R := pairCross M.centeredCov i j k l
    let T := pairCross (M.clippedCov Y) i j k l
    let e := M.blockDelta i j k l Y
    let E := M.pairEvent δ
    |pairedEventCov A B T E E - pairedEventCov A B R E E| ≤
      8 * b.crossFactor * crossSize R * e + 32 * b.crossFactor * e ^ 2 := by
  have hc := b.lower
  have hd0 := M.blockDelta_nonneg i j k l Y
  have hR := M.clipped_four_domain h hd Y (pairCross M.centeredCov i j k l)
    (fun _ _ ↦ by simpa using hd0) (fun _ _ ↦ M.centered_abs_two h _ _)
  have hT := M.clipped_four_domain h hd Y (pairCross (M.clippedCov Y) i j k l)
    (M.clipped_cross_change i j k l Y) (fun _ _ ↦ M.clipped_cross_two h Y _ _)
  have hp (A : Matrix (Fin 2) (Fin 2) ℝ) :
      (centeredArrayLaw (Fin d) A).real (M.pairEvent δ) ≤ 1 :=
    have := centeredArrayLaw_probability (Fin d) A
    measureReal_le_one
  have hm := M.measurable_pairEvent δ
  refine (hT.entry_change hR (by positivity) (by linarith) hm hm (M.pairEvent_even δ)
    (hp _) (hp _) (M.clipped_cross_change i j k l Y) hd0).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Bounds.crossFactor]
  ring

theorem Model.clipped_margin_bound (h : VarianceRegime M) (hd : fourDistinct i j k l)
    (δ : ℝ) (Y : Data n d) :
    let A := pairMargin (M.clippedCov Y) i j
    let B := pairMargin (M.clippedCov Y) k l
    let R := pairCross M.centeredCov i j k l
    let E := M.pairEvent δ
    |pairedEventCov A B R E E -
      pairedEventCov (pairMargin M.centeredCov i j) (pairMargin M.centeredCov k l) R E E| ≤
      b.marginFactor * crossSize R ^ 2 * quadraticLevel (d * 2) 1 * M.blockDelta i j k l Y := by
  have hc := b.lower
  have hm := M.measurable_pairEvent δ
  have he := M.pairEvent_even δ
  have hz : (Fintype.card (Fin 2) : ℝ) * (M.blockDelta i j k l Y / (b.c / 4)) ≤ 3 / 4 := by
    have ht := (M.blockDelta_le i j k l Y).trans (min_le_left (b.c / 64) (1 / 128))
    rw [Fintype.card_fin, Nat.cast_ofNat, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  refine ((M.centered_four_lower h hd).marginal_change (by positivity : 0 < b.c / 4)
    (by linarith) (crossSize_nonneg _) (crossSize_bound _) hm hm he he
    ((M.clipped_hermitian Y).submatrix _) ((M.clipped_hermitian Y).submatrix _)
    (M.blockDelta_nonneg i j k l Y) (M.clipped_left_change i j k l Y)
    (M.clipped_right_change i j k l Y) hz).trans_eq ?_
  rw [show b.c / 2 - b.c / 4 = b.c / 4 by ring]
  simp only [noiseSize, Bounds.marginFactor, Fintype.card_fin]
  ring

theorem Model.four_row_change (h : VarianceRegime M) (hd : fourDistinct i j k l)
    (δ : ℝ) (Y : Data n d) :
    |M.clippedChange δ i j k l Y| ≤ M.fourCoefficient i j k l * M.blockDelta i j k l Y +
      32 * b.crossFactor * M.blockDelta i j k l Y ^ 2 := by
  rw [clippedChange, M.Ψ_paired (M.clipped_hermitian Y) δ i j k l
    (M.clipped_posDef h Y i j k l).posSemidef, M.Ψ_paired M.centered_psd.1 δ i j k l
      (M.centered_psd.submatrix _)]
  refine (abs_sub_le _ _ _).trans ((add_le_add (M.clipped_cross_bound h hd δ Y)
    (M.clipped_margin_bound h hd δ Y)).trans_eq ?_)
  unfold fourCoefficient
  ring

end TMO
