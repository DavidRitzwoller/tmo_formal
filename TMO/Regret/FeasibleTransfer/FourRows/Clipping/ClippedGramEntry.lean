/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Clipping.LocalGram
import Mathlib.Tactic.Ring

/-!
# Pair-specific truncation of the positional corrections
-/

@[expose] public section
open Matrix Finset
open ELU
namespace TMO

variable {I : Type*} [Fintype I] [DecidableEq I] {c r : ℝ} {d : ℕ}
  {A P : Matrix I I ℝ} {L : I → ℝ} {i j k l : I}

/-- The cutoff depends only on the two selected rows. -/
noncomputable def clippedGramEntry (w : Fin d → ℝ) (δ : ℝ) (A P : Matrix I I ℝ)
    (L : I → ℝ) (c : ℝ) (p : Fin 2 × Fin 2) (i k : I) :=
  if i ≠ k ∧ max (L i) (L k) ≤ c / 192 then gramEntryRectangle w δ A P p i k else 0

noncomputable def gramEntryFactor (c : ℝ) := 216 * crossConstant (c / 4) (1 + c / 256)

theorem gramEntryFactor_nonneg (hc : 0 < c) : 0 ≤ gramEntryFactor c :=
  mul_nonneg (by norm_num) (crossConstant_nonneg _ (lt_add_of_pos_right _ (by positivity)))

theorem clippedGramEntry_abs (w : Fin d → ℝ) (δ : ℝ) (A P : Matrix I I ℝ)
    (L : I → ℝ) (c : ℝ) (p : Fin 2 × Fin 2) (i k : I) :
    |clippedGramEntry w δ A P L c p i k| ≤ 4 := by
  unfold clippedGramEntry
  split
  · exact gramEntryRectangle_abs ..
  · norm_num

theorem clippedGramEntry_sum (hr : FourLoads L i j k l r)
    (hd : fourDistinct i j k l) (hs : r ≤ c / 192) (w : Fin d → ℝ) (δ : ℝ) (A P : Matrix I I ℝ) :
    positionalSum (clippedGramEntry w δ A P L c) i j k l = gramEntries w δ A P i j k l := by
  refine sum_congr rfl fun p _ ↦ ?_
  exact ite_eq_left ⟨TMO.fourDistinct.cross hd p.1 p.2,
    (max_le (hr.left p.1) (hr.right p.2)).trans hs⟩

theorem GramLocal.entry_bound (h : GramLocal A P L c) (hi : L i ≤ r) (hk : L k ≤ r)
    (w : Fin d → ℝ) (δ : ℝ) (p : Fin 2 × Fin 2) :
    |clippedGramEntry w δ A P L c p i k| ≤
      gramEntryFactor c * (offWeight (fun u v ↦ |A u v|) i k * r +
        offWeight 1 i k * r ^ 2) := by
  have hu := gramEntryFactor_nonneg h.pos
  have hr := (h.nonneg i).trans hi
  unfold clippedGramEntry
  split
  · rename_i ha
    have h0 : 0 ≤ max (L i) (L k) := (h.nonneg i).trans (le_max_left _ _)
    have h1 := max_le hi hk
    have hx := gramEntryRectangle_bound (h.scale h0 ha.2) (h.gap ha.1)
      (h.removal i k _ (le_max_left _ _) (le_max_right _ _)) w δ p
    simp only [offWeight, ite_eq_right ha.1, Pi.one_apply, one_mul]
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ hu)
    gcongr
  · rw [abs_zero]
    have h1 := offWeight_nonneg (w := fun u v ↦ |A u v|) (fun _ _ ↦ abs_nonneg _) i k
    have h2 := offWeight_nonneg (w := (1 : I → I → ℝ)) (fun _ _ ↦ zero_le_one) i k
    positivity

end TMO
