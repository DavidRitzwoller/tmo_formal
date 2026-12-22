/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.TransferTriple
public import TMO.Regret.FeasibleTransfer.FourRows.Clipping.GramFourRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The four distinct rows in the fixed-bank comparison

The single-entry rectangles in `eq: fixed bank four index single entry rectangle`
are the clipped Gram entries in `ClippedGramEntry`. Their unrestricted sum vanishes
before integration by `eq: fixed bank four index positional cancellation`. The row sums below give
both product bounds following `eq: fixed bank four index general pointwise bound`.
-/

@[expose] public section
open ELU MeasureTheory Matrix Finset
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

theorem Model.gramLocal (Y : Data n d) :
    GramLocal M.units.mat (projection (primary Y)) (fun i ↦ M.rowLoad i Y) b.c :=
  ⟨b.lower, ⟨M.units.psd.1, M.units.lower⟩, M.units.diagonal,
    fun i k _ ↦ M.removal i k Y⟩

theorem Model.fourLoads (Y : Data n d) (i j k l : Fin n) :
    FourLoads (fun u ↦ M.rowLoad u Y) i j k l (M.loadMax i j k l Y) := by
  constructor <;> intro u <;> apply M.le_loadMax _ Y <;> fin_cases u <;> simp [pairRows]

theorem Model.inv_n_balance : (n : ℝ)⁻¹ ≤ b.C * M.V := by
  let i : Fin n := ⟨0, by have := M.three_le; omega⟩
  have h : 1 ≤ ∑ k, |M.units.mat i k| := by
    have h' := single_le_sum (f := fun k ↦ |M.units.mat i k|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
    simpa [M.units.diagonal] using h'
  rw [← one_div]
  exact (div_le_div_of_nonneg_right h M.n_pos.le).trans (M.balance i)

noncomputable def Bounds.transferFour (b : Bounds) :=
  gramFourFactor b.c * quadMomentFactor b.C b.loadMoment

theorem Bounds.transferFour_nonneg (b : Bounds) : 0 ≤ b.transferFour := by
  have := b.upper
  have := b.loadMoment_nonneg 1
  have := b.loadMoment_nonneg 2
  have := b.loadMoment_nonneg 3
  apply mul_nonneg (gramFourFactor_nonneg b.lower)
  unfold quadMomentFactor
  positivity

/-- All contributions from the four distinct labels, including the
cost of the positional completion and the exceptional projection event. -/
theorem Model.transfer_four_raw (hd : 1 ≤ d) (δ : ℝ) :
    |quadPart fourDistinct (M.changeMean δ)| ≤ b.transferFour * d * M.V ^ 3 := by
  let : Nonempty (Fin n) := ⟨⟨0, by have := M.three_le; omega⟩⟩
  have hr (i : Fin n) :
      (∑ k, |M.units.mat i k|) ≤ Fintype.card (Fin n) * (b.C * M.V) := by
    rw [Fintype.card_fin]
    exact (M.row_bound i).trans_eq (by ring)
  have hb : (Fintype.card (Fin n) : ℝ)⁻¹ ≤ b.C * M.V := by
    rw [Fintype.card_fin]
    exact M.inv_n_balance
  have hf (i j k l : Fin n) :
      Integrable (fun Y ↦ rowFourth primary i j k l Y *
        gramDifference M.θ δ M.units.mat (projection (primary Y)) ![i,j,k,l]) M.P := by
    simp_rw [← M.changeCov_endpoint]
    exact M.changeProduct_integrable δ i j k l
  have h := gram_four_rate M.θ δ M.units.mat (fun Y ↦ projection (primary Y))
    (fun Y i ↦ M.rowLoad i Y) primary M.loadMax b.lower hd M.units.psd.1 hr hb M.target_pos.le
    b.loadMoment_nonneg (.of_forall fun Y ↦ sum_center (Y 0))
    (.of_forall M.gramLocal) (.of_forall M.fourLoads) hf
    (fun i j k l m _ ↦ ((M.primaryFourth_moments i j k l).abs.mul
      ((M.loadMax_moments i j k l).pow m)).integrable)
    (fun i j k l m _ ↦ M.weighted_loadMax i j k l m)
  simp_rw [← M.changeCov_endpoint] at h
  exact h.trans_eq (by unfold Bounds.transferFour; ring)

theorem Model.transfer_four_bound (h : TransferRegime M) (δ : ℝ) :
    |quadPart fourDistinct (M.changeMean δ)| ≤ b.transferFour * (M.V * M.regretRate) ^ 2 := by
  refine (M.transfer_four_raw h.outcomes δ).trans ?_
  have ht := mul_le_mul_of_nonneg_left h.dimension_sq
    (mul_nonneg b.transferFour_nonneg (sq_nonneg M.V))
  linarith only [ht]

end TMO
