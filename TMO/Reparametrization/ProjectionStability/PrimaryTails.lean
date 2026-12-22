/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.Covariance.CenteredBounds
public import ELU.Probability.Gaussian.Concentration.GaussianNormTail
public import ELU.Asymptotics.Rates.GaussianLogThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian estimates for the projection event

Bound the primary squared norm below, and control each coordinate
of the centered vector and its image under the centered covariance.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Matrix Finset Filter Real
open scoped Matrix Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Lower-tail calculation in `eq: projection stability target norm probability`.
A trace of at least n/2 gives the cutoff n/4. -/
theorem Model.primary_norm_tail (hv : M.V ≤ 1 / 2) :
    M.P.real {Y | (∑ i, primary Y i ^ 2) ≤ (n : ℝ) / 4} ≤
      exp (-(1 / (32 * b.C)) / M.V) := by
  have hn := M.n_pos
  have hp := M.target_pos
  have hc := b.upper
  have htr : (n : ℝ) / 2 ≤ ∑ i, M.centeredCov i i := by
    rw [M.centered_trace]
    nlinarith [mul_le_mul_of_nonneg_left hv hn.le]
  have ht := M.centered_array.norm_lower_tail M.centered_psd.1 0 (M.outcomes.diagonal 0)
    (mul_pos hc M.unitScale_pos) M.centered_eigenvalue_le
  refine le_trans (measureReal_mono ?_) (ht.trans (Real.exp_le_exp.mpr ?_))
  · intro Y hy
    exact le_trans (show (∑ i, primary Y i ^ 2) ≤ (n : ℝ) / 4 from hy) (by linarith)
  · have he : -(1 / (32 * b.C)) / M.V =
        -(((n : ℝ) / 2) / (16 * (b.C * (n * M.V)))) := by field_simp; norm_num
    rw [he]
    exact neg_le_neg (div_le_div_of_nonneg_right htr (by positivity))

/-- The transformed primary column is Gaussian with covariance given by
the cubic matrix product in `eq: projection stability coordinate variances`. -/
theorem Model.weighted_primary_array :
    GaussianArray M.P (fun Y j ↦ M.centeredCov *ᵥ center (Y j))
      (M.centeredCov * M.centeredCov * M.centeredCovᵀ) M.outcomes.mat :=
  M.centered_array.rows M.centeredCov

/-- The same constant bounds the primary variances and the rescaled
weighted variances. -/
noncomputable def Bounds.coordBound (b : Bounds) : ℝ := 2 * (1 + b.C ^ 2)

theorem Bounds.coordBound_pos (b : Bounds) : 0 < b.coordBound := by
  unfold coordBound
  positivity

/-- Fixed multiplier in the projection event for a prescribed power q. -/
noncomputable def Bounds.cutoff (b : Bounds) (q : ℝ) : ℝ :=
  √(2 * b.coordBound * (q + 1))

theorem Bounds.cutoff_pos (b : Bounds) {q : ℝ} (hq : 0 < q) : 0 < b.cutoff q := by
  have := b.coordBound_pos
  unfold cutoff
  positivity

/-- Variance bound for a primary residual. -/
theorem Model.primary_var_le (hv : (2 * b.C + 1) * M.V ≤ 1) (i : Fin n) :
    Var[fun Y ↦ primary Y i; M.P] ≤ b.coordBound := by
  have hm := ((M.centered_array.joint.eval 0).eval i).aemeasurable
  unfold primary
  rw [← covariance_self hm, M.centered_array.cov, M.outcomes.diagonal, mul_one]
  exact (M.centered_diag_le hv i).trans (by unfold Bounds.coordBound; nlinarith [sq_nonneg b.C])

/-- Variance bound for a coordinate of the covariance-weighted vector. -/
theorem Model.weighted_primary_var_le (hv : (2 * b.C + 1) * M.V ≤ 1) (i : Fin n) :
    Var[fun Y ↦ (M.centeredCov *ᵥ primary Y) i; M.P] ≤ b.coordBound * (n * M.V) ^ 2 := by
  have hm := ((M.weighted_primary_array.joint.eval 0).eval i).aemeasurable
  unfold primary
  rw [← covariance_self hm, M.weighted_primary_array.cov, M.outcomes.diagonal, mul_one]
  refine (cubic_diagonal_le M.centered_psd M.centered_eigenvalue_le i).trans ?_
  refine (mul_le_mul_of_nonneg_left (M.centered_diag_le hv i) (sq_nonneg _)).trans ?_
  unfold Bounds.coordBound
  nlinarith [sq_nonneg ((n : ℝ) * M.V)]

end TMO
