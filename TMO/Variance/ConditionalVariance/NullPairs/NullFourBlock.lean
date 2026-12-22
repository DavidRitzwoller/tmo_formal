/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.NullPairs.NullPairGeometry
public import TMO.Shared.PairSums.SparseCompletion
import Mathlib.Tactic.Linarith

/-!
# Common bounds at the two endpoints in the fourth class
-/

@[expose] public section
open ELU Real Matrix MeasureTheory
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)
  {i j k l : Fin n} {r η δ : ℝ}

/-- The common mass envelope for both margins and both endpoints. -/
noncomputable def Model.blockEnvelope (η r : ℝ) : ℝ :=
  3 * exp 1 ^ 2 * M.V ^ η * exp (32 * M.level * r)

theorem Model.blockEnvelope_pos (η r : ℝ) : 0 < M.blockEnvelope η r := by
  have := M.target_pos
  unfold blockEnvelope
  positivity

theorem Model.nullMargin_mass (h : VarianceRegime M) (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η)
    (hr : r ≤ b.clipRadius) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (ha : A.PosSemidef) (hn : M.nullMargin r A) :
    (centeredArrayLaw (Fin d) A).real (M.pairEvent δ) ≤ M.blockEnvelope η r := by
  rw [pairEvent, weightedGramEvent_probability ha]
  refine M.null_block_mass h h1 hδ hr ?_ ?_ ?_
  · simpa using hn 0 0
  · simpa using hn 1 1
  · simpa using hn 0 1

/-- The rows are fixed. Both the centered and the clipped matrices
satisfy these four properties at the common perturbation radius. -/
structure NullBlock (M : Model b n d s) (i j k l : Fin n) (r : ℝ)
    (A B R : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  domain : CrossDomain A B R (b.c / 4) (1 + b.c / 256)
  left : M.nullMargin r A
  right : M.nullMargin r B
  cross : ∀ u v, |R u v - pairCross M.centeredCov i j k l u v| ≤ r

theorem Model.centered_nullBlock (h : VarianceRegime M)
    (hd : disjointZeros (fun i j ↦ M.units.mat i j) i j k l) (hr : 0 ≤ r) :
    NullBlock M i j k l r (pairMargin M.centeredCov i j) (pairMargin M.centeredCov k l)
      (pairCross M.centeredCov i j k l) := by
  have hc := b.lower
  refine ⟨?_, M.centered_nullMargin hd.2.1 hr, M.centered_nullMargin hd.2.2 hr,
    fun _ _ ↦ by simpa using hr⟩
  have hu := (M.centered_four_lower h hd.1).mono (show b.c / 4 ≤ b.c / 2 by linarith)
  exact hu.crossDomain (by linarith) (by norm_num : (0 : ℝ) ≤ 2)
    (fun _ _ ↦ M.centered_abs_two h _ _) (by norm_num; linarith)

theorem Model.clipped_nullBlock (h : VarianceRegime M)
    (hd : disjointZeros (fun i j ↦ M.units.mat i j) i j k l) (Y : Data n d) :
    NullBlock M i j k l (M.blockDelta i j k l Y)
      (pairMargin (M.clippedCov Y) i j) (pairMargin (M.clippedCov Y) k l)
      (pairCross (M.clippedCov Y) i j k l) :=
  ⟨M.clipped_four_domain h hd.1 Y _ (M.clipped_cross_change i j k l Y)
      (fun _ _ ↦ M.clipped_cross_two h Y _ _),
    M.perturbed_nullMargin hd.2.1 (M.clipped_left_change i j k l Y),
    M.perturbed_nullMargin hd.2.2 (M.clipped_right_change i j k l Y),
    M.clipped_cross_change i j k l Y⟩

variable {M} {A B R : Matrix (Fin 2) (Fin 2) ℝ}

theorem NullBlock.masses (hn : NullBlock M i j k l r A B R)
    (h : VarianceRegime M) (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η) (hr : r ≤ b.clipRadius) :
    (centeredArrayLaw (Fin d) A).real (M.pairEvent δ) ≤ M.blockEnvelope η r ∧
    (centeredArrayLaw (Fin d) B).real (M.pairEvent δ) ≤ M.blockEnvelope η r := by
  have hc : 0 < b.c / 4 := by have := b.lower; positivity
  exact ⟨M.nullMargin_mass h h1 hδ hr (hn.domain.lower.left.posDef hc).posSemidef hn.left,
    M.nullMargin_mass h h1 hδ hr (hn.domain.lower.right.posDef hc).posSemidef hn.right⟩

theorem NullBlock.single (hn : NullBlock M i j k l r A B R)
    (h : VarianceRegime M) (hd : fourDistinct i j k l) (hr : 0 ≤ r) (hs : r ≤ b.clipRadius)
    (u v : Fin 2) {x : ℝ} (hx : |x - pairCross M.centeredCov i j k l u v| ≤ r) :
    CrossDomain A B (Matrix.single u v x) (b.c / 4) (1 + b.c / 256) :=
  M.single_domain h u v hr hs
    (M.single_cross_gap h (four_cross_ne hd u v) (hx.trans hs))
    hn.domain.lower.left.hermitian hn.domain.lower.right.hermitian hn.left hn.right

end TMO
