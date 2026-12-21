import TMO.Regret.FeasibleTransfer.FourRows.GramPairRectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open TMO
open ELU Matrix

-- Four independent rows before projection. Removing the four positional changes
-- leaves a cubic error for any real weights.
example {d : ℕ} (hd : 1 ≤ d) (w : Fin d → ℝ) (δ : ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1 / 192) (h : GramRemoval 1 P ![0, 1, 2, 3] r) :
    |gramDifference w δ 1 P ![0,1,2,3] - gramEntries w δ 1 P 0 1 2 3| ≤
      27 * pairRectangleFactor (1 / 4) (1 + 1 / 256) * d * r ^ 3 := by
  have s : PairScale (1 / 4) (1 + 1 / 256) (3 * r) :=
    ⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩
  have hu : ∀ i : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) i i = 1 := by simp
  have hh := h.rectangle s hd .one hu (by
    convert spectralLower_identity (Fin 2 ⊕ Fin 2) using 1
    · ext (i|i) (j|j) <;>
        simp only [pairedCov, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
          fromBlocks_apply₂₂, transpose_apply, submatrix_apply] <;>
        fin_cases i <;> fin_cases j <;> rfl
    · norm_num) w δ
  refine hh.trans_eq ?_
  norm_num [quadInteraction, quadCross]
  ring
