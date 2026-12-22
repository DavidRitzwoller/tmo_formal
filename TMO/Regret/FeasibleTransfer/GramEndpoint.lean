/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Regression.RemovedCovariance
public import ELU.Probability.Gaussian.GramMatrices.Tails.CrossGramTail
public import ELU.Probability.Gaussian.Comparison.GaussianBlockComparison
public import ELU.Probability.Conditional.EventDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transforming the two pairs in a Gaussian Gram covariance separately
-/

@[expose] public section
open MeasureTheory Matrix Real
open ELU
namespace TMO

variable {I : Type*} {g : Fin 4 → I} {A P Q : Matrix I I ℝ}

/-- First two rows from P, last two rows from Q. The index map can repeat. -/
def gramRows (P Q : Matrix I I ℝ) (g : Fin 4 → I) : Matrix (Fin 4) I ℝ :=
  Matrix.of fun i k ↦ (if i < 2 then P else Q) (g i) k

variable [Fintype I]

noncomputable def gramEndpoint (A P Q : Matrix I I ℝ) (g : Fin 4 → I) :=
  gramRows P Q g * A * (gramRows P Q g)ᵀ

theorem gramEndpoint_psd (ha : A.PosSemidef) (P Q : Matrix I I ℝ) (g : Fin 4 → I) :
    (gramEndpoint A P Q g).PosSemidef := by
  rw [gramEndpoint, ← conjTranspose_eq_transpose_of_trivial]
  exact ha.mul_mul_conjTranspose_same _

theorem gramEndpoint_apply (A P Q : Matrix I I ℝ) (g : Fin 4 → I) (i j : Fin 4) :
    gramEndpoint A P Q g i j =
      ((if i < 2 then P else Q) * A * (if j < 2 then P else Q)ᵀ) (g i) (g j) := by
  simp only [gramEndpoint, Matrix.mul_apply, Matrix.transpose_apply, gramRows, Matrix.of_apply]

theorem gramRows_mix {d : ℕ} (P Q : Matrix I I ℝ) (g : Fin 4 → I) (x : Fin d → I → ℝ)
    (j : Fin d) (i : Fin 4) :
    mixRows (gramRows P Q g) x j i = mixRows (if i < 2 then P else Q) x j (g i) := rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ} {X : Ω → Fin d → I → ℝ}
  {B : Matrix (Fin d) (Fin d) ℝ}

theorem GaussianArray.gramEndpoint_cov (h : GaussianArray μ X A B) (ha : A.PosSemidef)
    (hb : B.PosDef) (P Q : Matrix I I ℝ) (g : Fin 4 → I) (δ : ℝ) :
    eventCov μ {ω | δ ≤ |rowGram (mixRows P (X ω)) (g 0) (g 1) / d|}
      {ω | δ ≤ |rowGram (mixRows Q (X ω)) (g 2) (g 3) / d|} =
      weightedGramCov hb.1.eigenvalues δ (gramEndpoint A P Q g) 0 1 2 3 := by
  obtain ⟨G,hg,_,he⟩ := (h.rows (gramRows P Q g)).weighted_gram hb
  rw [gramEndpoint, hg.weightedGramCov_eq (gramEndpoint_psd ha P Q g)]
  simp only [weightedGramEvent, Set.preimage_ofPred_eq, Fintype.card_fin, ← he,
    gramRows_mix, rowGram, show (0 : Fin 4) < 2 by decide, show (1 : Fin 4) < 2 by decide,
    show ¬(2 : Fin 4) < 2 by decide, show ¬(3 : Fin 4) < 2 by decide, ite_true, ite_false]

variable [DecidableEq I]

theorem GaussianArray.gramEndpoint_difference (h : GaussianArray μ X A B) (ha : A.PosSemidef)
    (hb : B.PosDef) (P : Matrix I I ℝ) (g : Fin 4 → I) (δ : ℝ) :
    let f := fun U V ↦ weightedGramCov hb.1.eigenvalues δ (gramEndpoint A U V g) 0 1 2 3
    eventDifferenceCov μ {ω | δ ≤ |rowGram (mixRows P (X ω)) (g 0) (g 1) / d|}
      {ω | δ ≤ |rowGram (X ω) (g 0) (g 1) / d|}
      {ω | δ ≤ |rowGram (mixRows P (X ω)) (g 2) (g 3) / d|}
      {ω | δ ≤ |rowGram (X ω) (g 2) (g 3) / d|} = f P P - f P 1 - (f 1 P - f 1 1) := by
  dsimp only [eventDifferenceCov]
  simp only [← TMO.GaussianArray.gramEndpoint_cov h ha hb, mixRows_one]

theorem gramEndpoint_one (A : Matrix I I ℝ) (g : Fin 4 → I) :
    gramEndpoint A 1 1 g = A.submatrix g g := by
  ext i j
  simp [gramEndpoint_apply]

theorem gramEndpoint_mixed (A P : Matrix I I ℝ) (g : Fin 4 → I)
    {i j : Fin 4} (hi : i < 2) (hj : 2 ≤ j) :
    gramEndpoint A P P g i j - gramEndpoint A P 1 g i j -
      (gramEndpoint A 1 P g i j - gramEndpoint A 1 1 g i j) =
        ((1 - P) * A * ((1 : Matrix I I ℝ) - P)ᵀ) (g i) (g j) := by
  simp only [gramEndpoint_apply, hi, not_lt.mpr hj, ite_true, ite_false, transpose_sub,
    transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply]
  ring

end TMO
