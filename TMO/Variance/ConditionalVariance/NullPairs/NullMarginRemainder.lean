/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.NullPairs.NullInteraction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The marginal remainder for disjoint null pairs

At a fixed cross position expand both margins about the identity,
then subtract. This gives the diagonal increment in the linear term.
The two quadratic errors have the same order after taking moments.
-/

@[expose] public section
open ELU Real Finset Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)
  {i j k l : Fin n} {η δ : ℝ}

noncomputable def Bounds.marginPenalty (b : Bounds) : ℝ :=
  4 * marginalRemainderConstant (b.c / 4) * (64 / b.c) ^ 2

theorem Bounds.marginPenalty_nonneg (b : Bounds) : 0 ≤ b.marginPenalty :=
  mul_nonneg (mul_nonneg (by norm_num) (marginalRemainderConstant_nonneg _)) (sq_nonneg _)

noncomputable def Model.squareWeight (i j k l : Fin n) : ℝ :=
  quadCross (fun u v ↦ M.centeredCov u v ^ 2) i j k l

theorem Model.squareWeight_nonneg (i j k l : Fin n) :
    0 ≤ M.squareWeight i j k l :=
  quadCross_nonneg (fun _ _ ↦ sq_nonneg _) i j k l

noncomputable def Model.marginError (δ : ℝ) (i j k l : Fin n) (Y : Data n d)
    (p : CrossPosition) : ℝ :=
  let R := pairCross M.centeredCov i j k l
  M.entryΨ δ (pairMargin (M.clippedCov Y) i j) (pairMargin (M.clippedCov Y) k l) R p -
    M.entryΨ δ (pairMargin M.centeredCov i j) (pairMargin M.centeredCov k l) R p -
    M.fourPiece δ i j k l Y p

theorem Model.marginError_le (h : VarianceRegime M)
    (hd : disjointZeros (fun i j ↦ M.units.mat i j) i j k l)
    (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η) (Y : Data n d) (p : CrossPosition) :
    let r := M.blockDelta i j k l Y
    |M.marginError δ i j k l Y p| ≤
      b.marginPenalty * quadraticLevel (d * 2) (log M.V⁻¹) ^ 2 *
        (pairCross M.centeredCov i j k l p.1 p.2) ^ 2 * (M.D ^ 2 + r ^ 2) *
          M.blockEnvelope η r := by
  let r := M.blockDelta i j k l Y
  have hr := M.blockDelta_nonneg i j k l Y
  have hs := M.blockDelta_le i j k l Y
  have h₀ := M.centered_nullBlock h hd hr
  have h₁ := M.clipped_nullBlock h hd Y
  have he := M.nullMargin_mass h h1 hδ hs .one (M.nullMargin_identity hr)
  obtain ⟨hu,hv⟩ := h₀.masses h h1 hδ hs
  obtain ⟨hu',hv'⟩ := h₁.masses h h1 hδ hs
  have hc := b.lower
  have hm := M.measurable_pairEvent δ
  have ht := M.pairEvent_sign δ
  have hx : 3 * b.c / 4 ≤ 1 - |pairCross M.centeredCov i j k l p.1 p.2| :=
    M.centered_cross_gap h (four_cross_ne hd.1 p.1 p.2)
  have hg := single_margin_change p.1 p.2 (by positivity : 0 < b.c / 2)
    (by linarith : b.c / 2 < 3 * b.c / 4) hx hm hm ht ht
    h₀.domain.lower.left.hermitian h₀.domain.lower.right.hermitian
    h₁.domain.lower.left.hermitian h₁.domain.lower.right.hermitian
    (add_nonneg M.D_pos.le hr) h₀.left h₀.right h₁.left h₁.right
    (M.margin_radius h hs) h.log (M.block_floor h h1 i j k l Y) he hu he hv hu' hv'
  rw [show 3 * b.c / 4 - b.c / 2 = b.c / 4 by ring, Fintype.card_fin] at hg
  dsimp only [marginError]
  rw [M.fourPiece_eq δ hd.1 Y p]
  refine hg.trans (mul_le_mul_of_nonneg_right ?_ (M.blockEnvelope_pos η r).le)
  calc
    _ = 2 * marginalRemainderConstant (b.c / 4) * (64 / b.c) ^ 2 *
        quadraticLevel (d * 2) (log M.V⁻¹) ^ 2 * (pairCross M.centeredCov i j k l p.1 p.2) ^ 2 *
        (M.D + r) ^ 2 := by
      simp only [noiseSize, Nat.cast_ofNat, r]
      ring
    _ ≤ _ := by
      have ht' := marginalRemainderConstant_nonneg (b.c / 4)
      refine (mul_le_mul_of_nonneg_left
        (show (M.D + r) ^ 2 ≤ 2 * (M.D ^ 2 + r ^ 2) by nlinarith [sq_nonneg (M.D - r)])
        (by positivity)).trans_eq ?_
      unfold Bounds.marginPenalty
      ring

theorem Model.marginError_sum (h : VarianceRegime M)
    (hd : disjointZeros (fun i j ↦ M.units.mat i j) i j k l)
    (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η) (Y : Data n d) :
    let r := M.blockDelta i j k l Y
    |∑ p, M.marginError δ i j k l Y p| ≤
      b.marginPenalty * quadraticLevel (d * 2) (log M.V⁻¹) ^ 2 *
        M.squareWeight i j k l * (M.D ^ 2 + r ^ 2) * M.blockEnvelope η r := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ ↦
    M.marginError_le h hd h1 hδ Y p).trans_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, squareWeight, quadCross_eq]
  rfl

end TMO
