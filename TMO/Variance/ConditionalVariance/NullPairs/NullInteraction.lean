/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.NullPairs.NullFourBlock
public import TMO.Variance.ConditionalVariance.NullPairs.FourLinear
public import TMO.Shared.PairSums.InteractionAverage
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cross interactions and single-entry changes for two spatial nulls
-/

@[expose] public section
open ELU Matrix Real Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)
  {i j k l : Fin n} {r η δ : ℝ} {A B R : Matrix (Fin 2) (Fin 2) ℝ}

/-- Selection covariance with only the indicated cross entry. -/
noncomputable def Model.entryΨ (δ : ℝ) (A B R : Matrix (Fin 2) (Fin 2) ℝ)
    (p : CrossPosition) : ℝ :=
  pairedEventCov A B (Matrix.single p.1 p.2 (R p.1 p.2)) (M.pairEvent δ) (M.pairEvent δ)

noncomputable def Model.interactionTerm (δ : ℝ) (A B R : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  pairedEventCov A B R (M.pairEvent δ) (M.pairEvent δ) - ∑ p, M.entryΨ δ A B R p

/-- Ordered products at distinct cross positions. -/
noncomputable def Model.interactionWeight (i j k l : Fin n) (r : ℝ) : ℝ :=
  quadInteraction (fun u v ↦ |M.centeredCov u v| + r) i j k l

theorem Model.interactionWeight_expand (i j k l : Fin n) (r : ℝ) :
    M.interactionWeight i j k l r =
      quadInteraction (fun u v ↦ |M.centeredCov u v|) i j k l +
      6 * crossSize (pairCross M.centeredCov i j k l) * r + 12 * r ^ 2 := by
  rw [interactionWeight, quadInteraction_shift, M.four_cross_size]

theorem Model.interactionWeight_nonneg (i j k l : Fin n) (hr : 0 ≤ r) :
    0 ≤ M.interactionWeight i j k l r :=
  quadInteraction_nonneg (fun _ _ ↦ add_nonneg (abs_nonneg _) hr) i j k l

theorem Model.single_sum_weight (i j k l : Fin n) (hr : 0 ≤ r) :
    (∑ p : CrossPosition, (|pairCross M.centeredCov i j k l p.1 p.2| + r) * r) ≤
      M.interactionWeight i j k l r := by
  have hu := quadInteraction_nonneg (fun u v ↦ abs_nonneg (M.centeredCov u v)) i j k l
  have hv := mul_nonneg (crossSize_nonneg (pairCross M.centeredCov i j k l)) hr
  rw [M.interactionWeight_expand, ← Finset.sum_mul, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul]
  change (crossSize (pairCross M.centeredCov i j k l) +
    (Fintype.card (Fin 2 × Fin 2) : ℝ) * r) * r ≤ _
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hu,hv,sq_nonneg r]

variable {M}

theorem NullBlock.interaction (hn : NullBlock M i j k l r A B R)
    (h : VarianceRegime M) (hd : fourDistinct i j k l) (hr : 0 ≤ r) (hs : r ≤ b.clipRadius)
    (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η) :
    |M.interactionTerm δ A B R| ≤ b.crossFactor * M.interactionWeight i j k l r *
      M.blockEnvelope η r := by
  have hc := b.lower
  have hm := M.measurable_pairEvent δ
  obtain ⟨hu,hv⟩ := hn.masses h h1 hδ hs
  have ht := hn.domain.interaction (fun u v ↦ hn.single h hd hr hs u v (hn.cross u v))
    (by positivity) (by linarith) hm hm (M.pairEvent_even δ) hu hv
  have hi : crossInteraction R ≤ M.interactionWeight i j k l r := by
    apply crossInteraction_le_quad
    intro u v
    have hg := abs_sub_le (R u v) (pairCross M.centeredCov i j k l u v) 0
    rw [sub_zero, sub_zero] at hg
    exact hg.trans ((add_le_add (hn.cross u v) le_rfl).trans_eq (add_comm _ _))
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi b.crossFactor_nonneg) (M.blockEnvelope_pos η r).le)

theorem NullBlock.entry_change (hn : NullBlock M i j k l r A B R)
    (h : VarianceRegime M) (hd : fourDistinct i j k l) (hr : 0 ≤ r) (hs : r ≤ b.clipRadius)
    (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η) (p : CrossPosition) :
    let T := pairCross M.centeredCov i j k l
    |M.entryΨ δ A B R p - M.entryΨ δ A B T p| ≤
      2 * b.crossFactor * ((|T p.1 p.2| + r) * r) * M.blockEnvelope η r := by
  have hc := b.lower
  have hm := M.measurable_pairEvent δ
  obtain ⟨hu,hv⟩ := hn.masses h h1 hδ hs
  have he := hn.cross p.1 p.2
  have hy := hn.single h hd hr hs p.1 p.2 (x := pairCross M.centeredCov i j k l p.1 p.2)
    (by simpa using hr)
  have ht := (hn.single h hd hr hs p.1 p.2 he).single_change hy (by positivity)
    (by linarith) hm hm (M.pairEvent_even δ) hu hv
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (M.blockEnvelope_pos η r).le)
  rw [mul_assoc (2 * crossConstant _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (add_le_add le_rfl he) he (abs_nonneg _) (by positivity))
    (mul_nonneg (by norm_num) b.crossFactor_nonneg)

theorem NullBlock.cross_sum (hn : NullBlock M i j k l r A B R)
    (h : VarianceRegime M) (hd : fourDistinct i j k l) (hr : 0 ≤ r) (hs : r ≤ b.clipRadius)
    (h1 : η ≤ 1) (hδ : δ ∈ M.thresholds η) :
    |∑ p, (M.entryΨ δ A B R p - M.entryΨ δ A B (pairCross M.centeredCov i j k l) p)| ≤
      2 * b.crossFactor * M.interactionWeight i j k l r * M.blockEnvelope η r := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ ↦
    hn.entry_change h hd hr hs h1 hδ p).trans ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (M.single_sum_weight i j k l hr)
    (mul_nonneg (by norm_num) b.crossFactor_nonneg)) (M.blockEnvelope_pos η r).le

end TMO
