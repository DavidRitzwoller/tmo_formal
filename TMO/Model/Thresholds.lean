/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Model.Risk
import ELU.Probability.Distributions.TailThreshold

/-!
# Finite threshold constraints in Lemma 4.1

Each row has at least one null partner. With atomless screening statistics
the finite constraints define a closed ray by continuity and monotonicity.
-/

@[expose] public section
open MeasureTheory Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Every row contains a null off-diagonal entry. -/
theorem Model.exists_null (i : Fin n) : ∃ k, k ≠ i ∧ M.units.mat i k = 0 := by
  by_contra h
  have hs : (univ.erase i) ⊆ {k ∈ (univ : Finset (Fin n)) | k ≠ i ∧ M.units.mat i k ≠ 0} := by
    intro k hk
    have hki := (mem_erase.mp hk).1
    exact mem_filter.mpr ⟨mem_univ k, hki, fun he ↦ h ⟨k, hki, he⟩⟩
  have hc := (card_le_card hs).trans (M.sparse i)
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hc
  exact M.sparsity_lt.not_ge hc

/-- The appendix's feasible screening continuity claim, prior to taking
absolute values. The exceptional null set may depend on the level. -/
def Model.ScreeningAtomless : Prop :=
  ∀ (i i' : Fin n) (a : ℝ), ∀ᵐ Y ∂M.P, screening Y 0 i i' ≠ a

/-- Lemma 4.1(i) reduced to the appendix's non-atomicity lemma.
The maximum over null pairs is expressed by one inequality for each pair. -/
theorem Model.thresholds_of_atomless (h : M.ScreeningAtomless) (η : ℝ) :
    (M.thresholds η).Nonempty ∧ M.thresholds η = Set.Ici (M.endpoint η) := by
  let I := {p : Fin n × Fin n // M.units.mat p.1 p.2 = 0}
  let X : I → Data n d → ℝ := fun p Y ↦ |screening Y 0 p.val.1 p.val.2|
  have hm (p : I) : Measurable (X p) := (measurable_screening 0 p.val.1 p.val.2).norm
  have ha (p : I) (a : ℝ) : ∀ᵐ Y ∂M.P, X p Y ≠ a := by
    filter_upwards [h p.val.1 p.val.2 a, h p.val.1 p.val.2 (-a)] with Y h₁ h₂
    exact fun he ↦ (eq_or_eq_neg_of_abs_eq he).elim h₁ h₂
  have he : M.thresholds η =
      {t : ℝ | 0 ≤ t ∧ ∀ p : I, M.P.real {Y | t ≤ X p Y} ≤ M.V ^ η} := by
    ext t
    exact ⟨fun ht ↦ ⟨ht.1, fun p ↦ ht.2 _ _ p.property⟩,
      fun ht ↦ ⟨ht.1, fun i i' hi ↦ ht.2 ⟨(i, i'), hi⟩⟩⟩
  unfold Model.endpoint
  rw [he]
  exact ELU.upperTail_threshold_ray X hm ha (Real.rpow_pos_of_pos M.target_pos η)

end TMO
