/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Shared.GaussianRepresentation.OracleScreen
public import TMO.Shared.Covariance.CenteredBounds
public import ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The rotated oracle probability

The first term of `eq: part i break` uses the exact residual regression,
orthogonal rotation and the normal approximation for weighted Gaussian
products. Equal row labels are included.
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Matrix Finset Real
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Mean of the rotated oracle Gram entry. -/
noncomputable def Model.oracleMean (i k : Fin n) : ℝ :=
  (∑ j, M.θ j) / d * M.centeredCov i k

/-- Variance of the rotated oracle Gram entry. -/
noncomputable def Model.oracleVar (i k : Fin n) : ℝ :=
  (∑ j, M.θ j ^ 2) / (d : ℝ) ^ 2 *
    (M.centeredCov i i * M.centeredCov k k + M.centeredCov i k ^ 2)

/-- The size condition on the centered covariance used for both terms. -/
def Model.smallCentering : Prop := (2 * b.C + 1) * M.V ≤ 1 / 2

theorem Model.centered_diag_bounds (hv : M.smallCentering) (i : Fin n) :
    1 / 2 ≤ M.centeredCov i i ∧ M.centeredCov i i ≤ 2 := by
  have he := abs_le.mp ((M.centered_error i i).trans hv)
  rw [M.units.diagonal] at he
  constructor <;> linarith

/-- A single rotation represents all the pairs on the original space. -/
theorem Model.oracle_representation :
    ∃ G : Data n d → Fin d → Fin n → ℝ,
      GaussianArray M.P G M.centeredCov (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      iIndepFun (fun j Y ↦ G Y j) M.P ∧
      ∀ Y i k, oracleScreen (M.oracle Y) i k =
        (∑ j, M.θ j * (G Y j i * G Y j k)) / d := by
  obtain ⟨G, hg, hi, he⟩ := M.oracle_regression.1.weighted_gram M.aux_posDef
  exact ⟨G, hg, hi, fun Y i k ↦ congrArg (fun t : ℝ ↦ t / d) (he Y i k)⟩

/-- The uniform bound in `eq: oracle component two tail approximation`.
The constant $B$ can be taken from the proved ELU Berry–Esseen theorem. -/
theorem Model.oracle_normal_error {B : ℝ} (hB : BerryEsseen.{0} B) (hb : 0 ≤ B)
    (hd : 0 < d) (hv : M.smallCentering) (i k : Fin n) (δ : ℝ) :
    |M.oracleProb i k δ - gaussianTail δ (M.oracleMean i k) (M.oracleVar i k)| ≤
      (128 * B * (b.C / b.c)) / √d := by
  obtain ⟨G, hg, _, he⟩ := M.oracle_representation
  have hp (r : Fin n) : 0 < M.centeredCov r r :=
    lt_of_lt_of_le (by norm_num) (M.centered_diag_bounds hv r).1
  unfold Model.oracleProb
  simp_rw [fun Y ↦ he Y i k]
  refine (hg.gram_tail_error hB hb i k (hp i) (hp k)
    (M.θ_sq_pos hd) M.θ_normalized δ).trans_eq ?_
  ring

end TMO
