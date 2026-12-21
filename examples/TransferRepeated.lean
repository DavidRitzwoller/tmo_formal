import TMO.Regret.FeasibleTransfer.RepeatedIndices.TransferRepeated

open TMO ELU Filter

-- One constant works simultaneously over all choices of the primary
-- outcome and both orders of every equal pair on the whole grid.
example {b : Bounds} {g : ℕ} {T : Type*} {A : ModelArray b T} {l : Filter T}
    (h : RegretRates A l) (G : Grid g) :
    ∀ᶠ t in l, ∀ j k,
      let M := (A.law t).withPrimary j
      let f := M.changeMean ((A.law t).thresholdAt G k)
      |quadPart (fun i j u v ↦ i = j ∨ u = v) f + quadPart sameOffPair f| ≤
        (b.transferDiagonal + b.transferEqual) * (M.V * M.regretRate) ^ 2 := by
  filter_upwards [h.transferReady G] with t ht j k
  obtain ⟨hr,_,hd⟩ := ht j k
  let M := (A.law t).withPrimary j
  dsimp only
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (M.transfer_diagonal_bound hr hd)
    (M.transfer_equal_bound hr _))
