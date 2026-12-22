/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.TransferFour

/-!
# The variance comparison for the fixed bank

This completes part (ii) of `lem: fixed bank feasible oracle conditional moments`
from all four cases of `lem: fixed bank feasible oracle covariance inputs`.
-/

@[expose] public section
open ELU Filter
namespace TMO

variable {b : Bounds} {n d s g : ℕ} (M : Model b n d s)
  {T : Type*} {A : ModelArray b T} {l : Filter T}

noncomputable def Bounds.transferVariance (b : Bounds) :=
  b.transferDiagonal + b.transferEqual + b.transferTriple + b.transferFour

theorem Bounds.transferVariance_nonneg (b : Bounds) : 0 ≤ b.transferVariance :=
  add_nonneg (add_nonneg (add_nonneg b.transferDiagonal_nonneg b.transferEqual_nonneg)
    b.transferTriple_nonneg) b.transferFour_nonneg

theorem Model.transfer_variance_bound (h : TransferRegime M) (hd : 128 ≤ d) {δ : ℝ}
    (hu : δ ≤ b.c / 4) (hs : M.thresholdSize δ) :
    M.transferVariance δ ≤ b.transferVariance * (M.V * M.regretRate) ^ 2 := by
  rw [M.transfer_classes, Bounds.transferVariance, add_mul, add_mul, add_mul]
  exact add_le_add (add_le_add (add_le_add
    ((le_abs_self _).trans (M.transfer_diagonal_bound h hu))
    ((le_abs_self _).trans (M.transfer_equal_bound h δ)))
    ((le_abs_self _).trans (M.transfer_triple_bound h hd hs)))
    ((le_abs_self _).trans (M.transfer_four_bound h δ))

/-- The threshold is chosen in the original order of the columns and is
held fixed as each column takes its turn as the primary outcome. -/
theorem RegretRates.transfer_variance (h : RegretRates A l) (G : Grid g) :
    A.TransferVarianceBounds l G := by
  refine ⟨b.transferVariance, b.transferVariance_nonneg, ?_⟩
  filter_upwards [h.transferReady G, h.sharedReady G] with t ht hs j k
  obtain ⟨hr,_,hd⟩ := ht j k
  obtain ⟨_,hn,hδ⟩ := hs j k
  exact ((A.law t).withPrimary j).transfer_variance_bound hr hn hd hδ

theorem RegretRates.transfer_bounds (h : RegretRates A l) (G : Grid g) :
    A.TransferBounds l G :=
  h.transfer_of_variance G (h.transfer_variance G)

theorem RegretRates.bank_bounds (h : RegretRates A l) (G : Grid g) :
    A.BankBounds l G :=
  h.bank_bounds_of_transfer G (h.transfer_bounds G)

end TMO
