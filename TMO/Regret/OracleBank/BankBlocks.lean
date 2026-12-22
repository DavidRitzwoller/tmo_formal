/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.OracleBank.AnchorMoments
public import TMO.Regret.OracleBank.BlockReplacement
import Mathlib.Tactic.Linarith

/-!
# The fixed block comparison in the population bank

Average over all cyclic blocks of a fixed size. Each member's outcome
is held out when forming the common comparison matrix.
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Matrix
namespace TMO
variable {b : Bounds} {n d s m : ℕ} (M : Model b n d s)

/-- Total expected cost of replacing one matrix by another. -/
noncomputable def Model.anchorCost {l : ℕ} (δ : ℝ) (f : Fin l ↪ Fin (d + 1))
    (e : Fin m ↪ Fin (d + 1)) : ℝ :=
  ∫ Y, quadraticCost (M.blockWeight δ f Y - M.blockWeight δ e Y) M.centeredCov ∂M.P

noncomputable def Model.anchorVariance (δ : ℝ) (e : Fin m ↪ Fin (d + 1)) : ℝ :=
  ∫ Y, quadraticVariance (M.blockWeight δ e Y) M.centeredCov ∂M.P

theorem Model.bank_block_loss (hm : 0 < m) (hd : m ≤ d) (δ : ℝ) {R V : ℝ}
    (hc : ∀ (e : Fin m ↪ Fin (d + 1)) (p : Fin (d + 1)),
      M.anchorCost δ (singletonBlock p) e ≤ R)
    (hv : ∀ e : Fin m ↪ Fin (d + 1), M.anchorVariance δ e ≤ V) :
    (∫ Y, blockLoss (M.bankValues δ Y) (M.bankTrace δ Y) (M.bankScale δ Y ^ 2) ∂M.P) ≤
      8 * R + 72 * (b.C ^ 2 / m) * V := by
  have hd' := hm.trans_le hd
  have ha := M.blockWeight_choice δ (singletonBlock 0)
  have hz (j : Fin d) : MemLp (fun Y ↦ M.bankValues δ Y j) 2 M.P :=
    M.bankEstimate_moments hd' j.succ δ 2 (by simp)
  simp_rw [M.bankTrace_eq hd', M.bankScale_sq hd']
  refine expected_loss_cyclic (X := M.bankValues δ)
    (t := fun Y ↦ (M.blockWeight δ (singletonBlock 0) Y * M.centeredCov).trace)
    (v := fun Y ↦ quadraticVariance (M.blockWeight δ (singletonBlock 0) Y) M.centeredCov)
    hm hd hz (ha.moments (fun a ↦ (a * M.centeredCov).trace) 2 (by simp))
    (ha.moments (fun a ↦ quadraticVariance a M.centeredCov)).integrable ?_
  intro e
  let f := e.trans (Fin.succEmb d)
  have hg := M.anchorColumns_array f
  have hb := TMO.MatrixChoice.block_replacement ha (M.blockWeight_choice δ f) hg
    (M.anchor_independent δ f) M.centered_psd (M.outcomes.psd.submatrix f)
    (fun j ↦ M.outcomes.diagonal (f j)) hm (M.anchor_square_sum f)
    (Z := fun Y j ↦ M.bankValues δ Y (e j)) (R := R) (fun j ↦ hz (e j))
    (fun j ↦ (M.anchor_cost_eq hd' δ f j).trans_le (hc f (f j))) (hc f 0)
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv f) (by positivity)))

end TMO
