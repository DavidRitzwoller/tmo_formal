/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Clipping.GramCompletion

/-!
# A uniform cubic envelope for the four-row comparison
-/

@[expose] public section
open Matrix
open ELU
namespace TMO

variable {I : Type*} [Fintype I] [DecidableEq I] {c r : ℝ} {d : ℕ}
  {A P : Matrix I I ℝ} {L : I → ℝ} {i j k l : I}

noncomputable def gramFourFactor (c : ℝ) :=
  max (27 * pairRectangleFactor (c / 4) (1 + c / 256))
    (max (20 * (192 / c) ^ 3) (gramEntryFactor c))

theorem gramFourFactor_nonneg (hc : 0 < c) : 0 ≤ gramFourFactor c :=
  (gramEntryFactor_nonneg hc).trans (le_max_of_le_right (le_max_right _ _))

theorem GramLocal.distinct_bound (h : GramLocal A P L c) (hr : FourLoads L i j k l r)
    (hd : fourDistinct i j k l) (hn : 1 ≤ d) (w : Fin d → ℝ) (δ : ℝ) :
    |gramDifference w δ A P ![i,j,k,l] -
      positionalSum (clippedGramEntry w δ A P L c) i j k l| ≤
      gramFourFactor c * d * quadRemainder (fun u v ↦ |A u v|) i j k l r := by
  have h0 := quadRemainder_nonneg (fun u v ↦ abs_nonneg (A u v)) i j k l
    ((h.nonneg _).trans (hr.left 0))
  rcases le_total r (c / 192) with hs | hs
  · exact (h.regular hr hs hd hn w δ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg d)) h0)
  have hn' : (1 : ℝ) ≤ d := by exact_mod_cast hn
  exact (h.exceptional hs i j k l w δ).trans (mul_le_mul_of_nonneg_right
    ((le_max_of_le_right (le_max_left _ _)).trans
      (le_mul_of_one_le_right (gramFourFactor_nonneg h.pos) hn')) h0)

theorem GramLocal.repeated_bound (h : GramLocal A P L c) (hr : FourLoads L i j k l r)
    (hd : ¬ fourDistinct i j k l) (hn : 1 ≤ d) (w : Fin d → ℝ) (δ : ℝ) :
    |positionalSum (clippedGramEntry w δ A P L c) i j k l| ≤
      gramFourFactor c * d * quadRemainder (fun u v ↦ |A u v|) i j k l r := by
  have h0 := quadRemainder_nonneg (fun u v ↦ abs_nonneg (A u v)) i j k l
    ((h.nonneg _).trans (hr.left 0))
  have hn' : (1 : ℝ) ≤ d := by exact_mod_cast hn
  exact (h.repeated hr hd w δ).trans (mul_le_mul_of_nonneg_right
    ((le_max_of_le_right (le_max_right _ _)).trans
      (le_mul_of_one_le_right (gramFourFactor_nonneg h.pos) hn')) h0)

end TMO
