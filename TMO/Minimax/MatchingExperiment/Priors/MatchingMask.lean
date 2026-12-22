/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.MatchingExperiment.MatchingRowSum
public import ELU.Probability.Gaussian.Arrays.ConstantComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Replacing the constant coordinates of a matching experiment

After averaging over diffuse means, the constant directions have
variance m² + 1 + θ ∑ⱼ wⱼ. Replacing their variance
by m² leaves a common Gaussian component and the centered perturbations.
-/

@[expose] public section
open MeasureTheory Finset Real Matrix
open ELU
namespace TMO

variable {R D J : Type*} [Fintype D] [Fintype J] {n : ℕ} {θ : ℝ}

theorem matching_mask {w : J → ℝ} (v : J → Pairing R (Fin n)) (a : ℝ) :
    let B := matchingCov θ w v
    let c := 1 + θ * ∑ j, w j
    B - c • meanProjection n + a • meanProjection n =
      (a - 1) • meanProjection n + layerCov residualMatch θ w v := by
  dsimp only
  rw [matchingLayers_shift w θ v, add_smul, sub_smul, one_smul]
  abel

theorem matching_mask_event [Nonempty D] {w : J → ℝ} (v : J → Pairing R (Fin n))
    (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1) (hn : 0 < n) (hθ : 0 ≤ θ)
    (hs : Fintype.card J * θ < 1) {E : Set (D → Fin n → ℝ)} (he : MeasurableSet E) :
    let a := (Fintype.card D : ℝ) ^ 2
    |(∫ m, (shiftedArrayLaw (matchingCov θ w v) m).real E ∂meanPrior D n a) -
      (centeredArrayLaw D ((a - 1) • meanProjection n + layerCov residualMatch θ w v)).real E| ≤
        √(1 / (Fintype.card D : ℝ) ^ 3) := by
  intro a
  let B := matchingCov θ w v
  let c := 1 + θ * ∑ j, w j
  have hp : 0 < a := by unfold a; positivity
  have hc : 0 ≤ c ∧ c ≤ 2 := by
    have ht := matchingLayers_size w θ hθ hw
    unfold c
    constructor <;> linarith [ht.1, ht.2]
  have hB : B.PosSemidef :=
    ((matchingCov_lower w θ v hθ hw).posDef (sub_pos.mpr hs)).posSemidef
  have hR : (B - c • meanProjection n).PosSemidef :=
    remove_constant_psd hB (matchingLayers_row w v θ)
  have hd : (a + c) / a - 1 ≤ 2 / a := by
    rw [add_div, div_self hp.ne', add_comm, add_sub_cancel_right]
    exact div_le_div_of_nonneg_right hc.2 hp.le
  have hu := constant_noise_distance hR hn hp (le_add_of_nonneg_right hc.1) hd he
  have hv : B - c • meanProjection n + (a + c) • meanProjection n = B + a • meanProjection n := by
    rw [add_smul a c]
    abel
  rw [hv, matching_mask (w := w) (θ := θ) v a] at hu
  rw [shiftedArrayLaw_integrated hB hp.le he]
  exact hu

end TMO
