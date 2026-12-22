/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.OracleBank.AnchorIndependence
public import ELU.Statistics.Selection.BlockAveraging
public import ELU.Statistics.Covariance.RegressionBound
import Mathlib.Tactic.Ring

/-!
# Quadratic identities for the population bank
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Matrix Real
namespace TMO
variable {b : Bounds} {n d s m : ℕ} (M : Model b n d s)

theorem Model.anchor_square_sum (e : Fin m ↪ Fin (d + 1)) :
    (∑ i, ∑ j, (M.outcomes.mat.submatrix e e) i j ^ 2) ≤ (m : ℝ) * b.C ^ 2 := by
  have hs := rowSelection_bound e
  have ht := (hs.mul (euclideanBound_of_psd_upper M.outcomes.psd b.upper.le
    M.outcomes.upper)).mul hs.transpose
  rw [rowSelection_mul, one_mul, mul_one] at ht
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ ht.transpose.column_sq i
  simpa only [transpose_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] using hb

theorem Model.bankEstimate_quadratic (hd : 0 < d) (p : Fin (d + 1)) (δ : ℝ) (Y : Data n d) :
    M.bankEstimate p δ Y =
      quadraticValue (M.blockWeight δ (singletonBlock p) Y) (center (Y p)) := by
  rw [blockWeight, M.blockMask_singleton hd, quadraticValue_scale, bankEstimate, div_eq_inv_mul]

theorem Model.bankEstimate_moments (hd : 0 < d) (p : Fin (d + 1)) (δ : ℝ) :
    AllMoments M.P (M.bankEstimate p δ) := by
  have hg := M.centered_array.column p (M.outcomes.diagonal p)
  rw [show M.bankEstimate p δ = _ from funext (M.bankEstimate_quadratic hd p δ)]
  exact (M.blockWeight_choice δ (singletonBlock p)).quadratic_moments hg

theorem Model.bankTrace_eq (hd : 0 < d) (δ : ℝ) (Y : Data n d) :
    M.bankTrace δ Y = (M.blockWeight δ (singletonBlock 0) Y * M.centeredCov).trace := by
  rw [blockWeight, M.blockMask_zero hd, Matrix.smul_mul, trace_smul, smul_eq_mul,
    bankTrace, div_eq_inv_mul]

theorem Model.bankScale_sq (hd : 0 < d) (δ : ℝ) (Y : Data n d) :
    M.bankScale δ Y ^ 2 =
      quadraticVariance (M.blockWeight δ (singletonBlock 0) Y) M.centeredCov := by
  have hs := (M.blockMask_choice δ (singletonBlock 0)).symmetric Y
  rw [M.blockMask_zero hd] at hs
  have hn := quadraticVariance_nonneg M.centered_psd hs
  unfold quadraticVariance at hn
  rw [blockWeight, M.blockMask_zero hd, quadraticVariance_scale, quadraticVariance,
    bankScale, div_pow,
    Real.sq_sqrt hn, inv_pow, div_eq_inv_mul]

theorem Model.anchor_cost_eq (hd : 0 < d) (δ : ℝ) (e : Fin m ↪ Fin (d + 1)) (j : Fin m) :
    (∫ Y, (M.bankEstimate (e j) δ Y -
      quadraticValue (M.blockWeight δ e Y) (center (Y (e j)))) ^ 2 ∂M.P) =
    ∫ Y, quadraticCost (M.blockWeight δ (singletonBlock (e j)) Y - M.blockWeight δ e Y)
      M.centeredCov ∂M.P := by
  simp_rw [M.bankEstimate_quadratic hd]
  exact (M.blockWeight_choice δ (singletonBlock (e j))).quadratic_difference
    (M.blockWeight_choice δ e) (M.centered_array.column (e j) (M.outcomes.diagonal _))
    M.centered_psd (M.anchor_difference_independent δ e j)

end TMO
