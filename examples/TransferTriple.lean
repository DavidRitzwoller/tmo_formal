import TMO.Regret.FeasibleTransfer.ThreeRows.TransferTriple

open TMO ELU Filter

-- One aggregate bound for all repeated-index cases in the transfer
-- variance, including the terms with exactly three distinct rows.
example {b : Bounds} {g : ℕ} {T : Type*} {A : ModelArray b T} {l : Filter T}
    (h : RegretRates A l) (G : Grid g) :
    ∀ᶠ t in l, ∀ j k,
      let M := (A.law t).withPrimary j
      let δ := (A.law t).thresholdAt G k
      |M.transferVariance δ - quadPart fourDistinct (M.changeMean δ)| ≤
        (b.transferDiagonal + b.transferEqual + b.transferTriple) *
          (M.V * M.regretRate) ^ 2 := by
  filter_upwards [h.transferReady G, h.sharedReady G] with t ht hs j k
  obtain ⟨hr,_,hd⟩ := ht j k
  obtain ⟨_,hn,hδ⟩ := hs j k
  let M := (A.law t).withPrimary j
  dsimp only
  rw [M.transfer_classes, add_sub_cancel_right, add_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (M.transfer_diagonal_bound hr hd)
      (M.transfer_equal_bound hr _))) (M.transfer_triple_bound hr hn hδ))
