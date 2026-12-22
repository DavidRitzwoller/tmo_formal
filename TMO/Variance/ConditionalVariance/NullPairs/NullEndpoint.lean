/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.NullPairs.NullMarginRemainder
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The exact endpoint decomposition for the fourth class

In the notation of `eq: feasible class exact endpoint decomposition`,
separate the interaction at each endpoint, the change of the cross
entry and the change of margins at the original cross entry.
-/

@[expose] public section
open ELU Real Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)
  {i j k l : Fin n} {η δ : ℝ}

theorem Model.four_endpoint (h : VarianceRegime M) (δ : ℝ) (i j k l : Fin n) (Y : Data n d) :
    let A := pairMargin M.centeredCov i j
    let B := pairMargin M.centeredCov k l
    let R := pairCross M.centeredCov i j k l
    let A' := pairMargin (M.clippedCov Y) i j
    let B' := pairMargin (M.clippedCov Y) k l
    let R' := pairCross (M.clippedCov Y) i j k l
    M.clippedChange δ i j k l Y - M.fourLinear δ i j k l Y =
      M.interactionTerm δ A' B' R' - M.interactionTerm δ A B R +
        (∑ p, (M.entryΨ δ A' B' R' p - M.entryΨ δ A' B' R p)) +
        ∑ p, M.marginError δ i j k l Y p := by
  rw [clippedChange, M.Ψ_paired (M.clipped_hermitian Y) δ i j k l
    (M.clipped_posDef h Y i j k l).posSemidef, M.Ψ_paired M.centered_psd.1 δ i j k l
      (M.centered_psd.submatrix _)]
  simp only [fourLinear, interactionTerm, marginError, sum_sub_distrib]
  abel

noncomputable def Model.fourPenalty (i j k l : Fin n) : ℝ :=
  b.marginPenalty * quadraticLevel (d * 2) (log M.V⁻¹) ^ 2 * M.squareWeight i j k l

theorem Model.fourPenalty_nonneg (i j k l : Fin n) : 0 ≤ M.fourPenalty i j k l :=
  mul_nonneg (mul_nonneg b.marginPenalty_nonneg (sq_nonneg _)) (M.squareWeight_nonneg _ _ _ _)

theorem Model.four_remainder (h : VarianceRegime M)
    (hd : disjointZeros (fun i j ↦ M.units.mat i j) i j k l)
    (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η) (Y : Data n d) :
    let r := M.blockDelta i j k l Y
    |M.clippedChange δ i j k l Y - M.fourLinear δ i j k l Y| ≤
      (4 * b.crossFactor * M.interactionWeight i j k l r +
        M.fourPenalty i j k l * (M.D ^ 2 + r ^ 2)) * M.blockEnvelope η r := by
  have hr := M.blockDelta_nonneg i j k l Y
  have hs := M.blockDelta_le i j k l Y
  have h₀ := M.centered_nullBlock h hd hr
  have h₁ := M.clipped_nullBlock h hd Y
  have hi := (abs_sub _ _).trans (add_le_add (h₁.interaction h hd.1 hr hs h1 hδ)
    (h₀.interaction h hd.1 hr hs h1 hδ))
  have ht := (abs_add_le _ _).trans (add_le_add hi (h₁.cross_sum h hd.1 hr hs h1 hδ))
  rw [M.four_endpoint h]
  refine (abs_add_le _ _).trans ((add_le_add ht (M.marginError_sum h hd h1 hδ Y)).trans_eq ?_)
  unfold fourPenalty
  ring

end TMO
