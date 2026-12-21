import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.GramPairTaylor

open TMO
open ELU Matrix Real

-- Identical first rows of the two pairs. The reference is the
-- covariance of (Z₀,Z₁,Z₀,Z₂) for independent unit-variance entries.
example {d : ℕ} (hd : 128 ≤ d) (u v : ℝ) :
    let f : Fin 4 → Fin 3 := ![0,1,0,2]
    let B := (1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix f f
    ‖arrayPhi (gramPairSymbol (fun _ : Fin d ↦ 1) u v) B‖ ≤ 1 / gramDenominator 1 u v ^ 16 := by
  intro f B
  have hb : GramReference B :=
    ⟨PosSemidef.one.submatrix f, fun i ↦ by simp [B],
      by norm_num [B, f, Matrix.one_apply], by norm_num [B, f, Matrix.one_apply],
      by norm_num [B, f, Matrix.one_apply]⟩
  have hs := (hb.geometry (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (inCovBall_self hb.psd le_rfl)).2
  exact gramPairSymbol_decay hd hs hb.psd one_pos (fun _ ↦ le_rfl) u v
