/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Bias.Residualization.StrongSelection
public import ELU.Algebra.FiniteSums.SparseLargeEntries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing weak and strong spatial pairs

Use the row sparsity bound for weak entries and the row balance
bound for strong entries, including the diagonal.
-/

@[expose] public section
open MeasureTheory ELU Real Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} {B : ℝ} (M : Model b n d s)

/-- The two contributions in `eq: feasible strong pair aggregate` that
have the same rate as the weak-pair term. -/
noncomputable def Bounds.sparseConstant (b : Bounds) : ℝ :=
  1536 * b.firstR + 288 * b.C ^ 2 * b.firstR

theorem Bounds.sparseConstant_nonneg (b : Bounds) : 0 ≤ b.sparseConstant := by
  have := b.firstR_nonneg
  unfold sparseConstant
  positivity

theorem Model.sparse_selection_rows (hB : BerryEsseen.{0} B) (hb : 0 ≤ B)
    (h : CorrectionRegime M) (δ : ℝ) :
    |M.sparseEffect δ| ≤ ((s : ℝ) + 1) / n * (768 * b.firstR * (M.V * √d)) +
      8 * b.C * M.V * (b.strongConstant B / √d + 36 * b.firstR * (M.V * √d)) := by
  let f (i k : Fin n) := if M.units.mat i k = 0 then 0 else
    ∫ Y, primaryProduct i k Y * M.ΔH i k δ Y ∂M.P
  have hp := M.target_pos
  have hf := b.firstR_nonneg
  have hc := b.strongConstant_nonneg hb
  have he (i k : Fin n) :
      |f i k| ≤ ∫ Y, |primaryProduct i k Y| * |M.ΔH i k δ Y| ∂M.P := by
    unfold f
    split
    · rw [abs_zero]
      exact integral_nonneg fun _ ↦ by positivity
    · exact abs_integral_mul_le_abs _ _ _
  have ht := sparse_large_sum (fun i k ↦ M.units.mat i k) f (by norm_num : (0 : ℝ) < 1 / 8)
    M.row_bound M.sparse (fun i k hk ↦ by simp [f,hk])
    (by positivity : 0 ≤ 768 * b.firstR * (M.V * √d))
    (by positivity : 0 ≤ b.strongConstant B / √d + 36 * b.firstR * (M.V * √d))
    (fun i k hw ↦ (he i k).trans (M.weak_selection h.outcomes h.centering i k hw δ))
    (fun i k _ ↦ (he i k).trans (M.strong_selection hB hb h i k δ))
  have hn := M.n_pos
  rw [Fintype.card_fin] at ht
  rw [sparseEffect, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
  refine (div_le_div_of_nonneg_right ht (sq_nonneg _)).trans_eq ?_
  field_simp

/-- Part (ii) of the signed feasible-selection calculation. -/
theorem Model.sparse_selection (hB : BerryEsseen.{0} B) (hb : 0 ≤ B)
    (h : CorrectionRegime M) (δ : ℝ) :
    |M.sparseEffect δ| ≤ 8 * b.C * b.strongConstant B * (M.V / √d) +
      b.sparseConstant * ((s : ℝ) / n * M.V * √d) := by
  have hn := M.n_pos
  have hp := M.target_pos
  have hf := b.firstR_nonneg
  have hc := b.upper
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast M.sparsity_pos
  refine (M.sparse_selection_rows hB hb h δ).trans ?_
  rw [mul_add (8 * b.C * M.V)]
  have h1 : ((s : ℝ) + 1) / n ≤ 2 * s / n :=
    div_le_div_of_nonneg_right (by linarith) hn.le
  have h2 : M.V ≤ b.C * ((s : ℝ) / n) := M.target_bounds.2.trans (by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hc.le hs) hn.le)
  refine (add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * b.C))
      (by positivity : 0 ≤ 36 * b.firstR * (M.V * √d))))).trans_eq ?_
  unfold Bounds.sparseConstant
  ring

end TMO
