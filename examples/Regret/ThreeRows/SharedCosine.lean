import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.SharedCosine

open TMO
open ELU Matrix

-- Split an originally identical row into two rows of correlation 1 - t.
-- The coefficient can be chosen before t.
example {d : ℕ} (hd : 128 ≤ d) {a : ℝ} (ha : 0 < a) :
    let w := fun _ : Fin d ↦ (1 : ℝ)
    ∃ χ : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 16 →
      |gramSquare w a sharedReference -
        gramSquare w a (sharedReference + t • (1 - sharedReference)) - t * χ| ≤
          rectangleCost a * (2 * gramPairConstant 1 1 * d * t * t) := by
  intro w
  obtain ⟨χ,_,h⟩ := sharedGramSquare_change (w := w) hd one_pos one_pos
    (fun _ ↦ le_rfl) (fun _ ↦ (abs_one : |(1 : ℝ)| = 1).le) ha
  refine ⟨χ, fun t ht hu ↦ ?_⟩
  have hb := sharedReference_gram.psd
  have h0 := inCovBall_self hb ht
  have h1 := TMO.InCovBall.chord sharedReference_identity hb ht (by linarith)
  have hm : SharedMixed
      (sharedReference - (sharedReference + t • (1 - sharedReference)) -
        (sharedReference - sharedReference)) t := by
    constructor
    · intro i
      simp [sharedReference_gram.diag]
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        sharedReference, submatrix_apply, Matrix.one_apply]
      norm_num [sharedTuple]
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        sharedReference, submatrix_apply, Matrix.one_apply]
      norm_num [sharedTuple]
  have hp := h ht hu ht ⟨h0,h1,fun i j ↦ (abs_sub_comm _ _).trans_le (h1.2 i j)⟩
    ⟨h0,h0,fun i j ↦ by simpa using ht⟩ hm
  simpa using hp
