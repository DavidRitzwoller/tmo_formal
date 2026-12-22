/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.SharedCosine
public import ELU.Probability.Gaussian.GramMatrices.GramBlockMarginals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Converting the open square to weak Gram thresholds
-/

@[expose] public section
open MeasureTheory Matrix Real Set
open ELU
namespace TMO

variable {d : ℕ} {S : Matrix (Fin 4) (Fin 4) ℝ}

theorem weightedGramEvent_compl {I : Type*} (hd : 0 < d)
    (w : Fin d → ℝ) (δ : ℝ) (i j : I) :
    (weightedGramEvent w δ i j)ᶜ = {x | |gramComponent w i j x| < δ * √d} := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  ext x
  simp only [weightedGramEvent, mem_compl_iff, mem_ofPred_eq, not_le, gramComponent,
    Fintype.card_fin, abs_div, abs_of_pos hp, abs_of_pos (sqrt_pos_of_pos hp)]
  rw [div_lt_iff₀ hp, div_lt_iff₀ (sqrt_pos_of_pos hp), mul_assoc, mul_self_sqrt hp.le]

/-- Scalar marginal depending only on two variances and one covariance. -/
noncomputable def gramMargin {I : Type*} (w : Fin d → ℝ) (δ : ℝ)
    (A : Matrix I I ℝ) (i j : I) : ℝ :=
  gaussianGramTail w δ √(A i i * A j j) (A i j / √(A i i * A j j))

theorem weightedGramCov_square (hd : 0 < d) (hs : S.PosSemidef) (w : Fin d → ℝ) (δ : ℝ) :
    weightedGramCov w δ S 0 1 2 3 =
      gramSquare w (δ * √d) S - (1 - gramMargin w δ S 0 1) * (1 - gramMargin w δ S 2 3) := by
  have := centeredArrayLaw_probability (Fin d) S
  rw [weightedGramCov, ← eventCov_compl_compl _ (measurableSet_weightedGramEvent _ _ _ _)
    (measurableSet_weightedGramEvent _ _ _ _), eventCov,
    measureReal_compl (measurableSet_weightedGramEvent _ _ _ _),
    measureReal_compl (measurableSet_weightedGramEvent _ _ _ _), probReal_univ,
    weightedGramEvent_compl hd, weightedGramEvent_compl hd,
    weightedGramEvent_probability hs, weightedGramEvent_probability hs]
  rfl

end TMO
