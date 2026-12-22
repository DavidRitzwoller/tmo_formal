/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.GramEndpoint
public import TMO.Regret.FeasibleTransfer.ThreeRows.SharedCovariance
import Mathlib.Tactic.Linarith

/-!
# Entrywise bounds for the four endpoints of a change of row transformation
-/

@[expose] public section
open Matrix Real
open ELU
namespace TMO

variable {I : Type*} [Fintype I] [DecidableEq I] {A P R S : Matrix I I ℝ} {g : Fin 4 → I}
  {q r : ℝ}

theorem RemovalBound.selected {i j : I} (h : RemovalBound A P i j r)
    (hr : R = P ∨ R = 1) (hs : S = P ∨ S = 1) :
    |(R * A * Sᵀ) i j - A i j| ≤ 3 * r := by
  have hp := (abs_nonneg _).trans h.left
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  · exact h.fitted
  · have he := h.left
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, abs_sub_comm] at he
    rw [transpose_one, Matrix.mul_one]
    linarith
  · have he := h.right
    rw [transpose_sub, transpose_one, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply,
      abs_sub_comm] at he
    rw [Matrix.one_mul]
    linarith
  · simp only [transpose_one, Matrix.mul_one, Matrix.one_mul, sub_self, abs_zero]
    positivity

/-- Uniform bounds on the removed covariances, restricted to the four rows. -/
def GramRemoval (A P : Matrix I I ℝ) (g : Fin 4 → I) (r : ℝ) : Prop :=
  ∀ i j, RemovalBound A P (g i) (g j) r

theorem GramRemoval.change (h : GramRemoval A P g r) (hr : R = P ∨ R = 1)
    (hs : S = P ∨ S = 1) (i j : Fin 4) :
    |gramEndpoint A R S g i j - A (g i) (g j)| ≤ 3 * r := by
  have hh (k : Fin 4) : (if k < 2 then R else S) = P ∨ (if k < 2 then R else S) = 1 := by
    split
    · exact hr
    · exact hs
  rw [gramEndpoint_apply]
  exact TMO.RemovalBound.selected (h i j) (hh i) (hh j)

theorem GramRemoval.between (h : GramRemoval A P g r) {U V : Matrix I I ℝ}
    (hr : R = P ∨ R = 1) (hs : S = P ∨ S = 1) (hu : U = P ∨ U = 1) (hv : V = P ∨ V = 1)
    (i j : Fin 4) :
    |gramEndpoint A R S g i j - gramEndpoint A U V g i j| ≤ 6 * r := by
  refine (abs_sub_le _ (A (g i) (g j)) _).trans ?_
  rw [abs_sub_comm (A _ _)]
  linarith only [h.change hr hs i j, h.change hu hv i j]

theorem gramEndpoint_margins (A P : Matrix I I ℝ) (g : Fin 4 → I) :
    GramMargins (gramEndpoint A P P g) (gramEndpoint A P 1 g)
      (gramEndpoint A 1 P g) (gramEndpoint A 1 1 g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    simp [gramEndpoint_apply, hi, hj]
  · intro i j hi hj
    simp [gramEndpoint_apply, hi, hj]
  · intro i j hi hj
    simp [gramEndpoint_apply, not_lt.mpr hi, not_lt.mpr hj]
  · intro i j hi hj
    simp [gramEndpoint_apply, not_lt.mpr hi, not_lt.mpr hj]

theorem GramRemoval.shared (h : GramRemoval A P g r) (ha : A.PosSemidef)
    (hq : ∀ i j, |A (g i) (g j) - sharedReference i j| ≤ q) :
    SharedEndpoints (q + 6 * r) (6 * r)
      ((((1 : Matrix I I ℝ) - P) * A * ((1 : Matrix I I ℝ) - P)ᵀ) (g 0) (g 2))
      (gramEndpoint A P P g) (gramEndpoint A P 1 g)
      (gramEndpoint A 1 P g) (gramEndpoint A 1 1 g) := by
  have ht : 0 ≤ r := (abs_nonneg _).trans (h 0 0).left
  have hp : P = P ∨ P = 1 := Or.inl rfl
  have hi : (1 : Matrix I I ℝ) = P ∨ (1 : Matrix I I ℝ) = 1 := Or.inr rfl
  have hh {R S} (hr : R = P ∨ R = 1) (hs : S = P ∨ S = 1) :
      InCovBall sharedReference (q + 6 * r) (gramEndpoint A R S g) := by
    refine ⟨gramEndpoint_psd ha _ _ _, fun i j ↦ ?_⟩
    refine (abs_sub_le _ (A (g i) (g j)) _).trans ?_
    linarith only [h.change hr hs i j, hq i j, ht]
  exact ⟨⟨hh hp hp, hh hp hi, h.between hp hp hp hi⟩,
    ⟨hh hi hp, hh hi hi, h.between hi hp hi hi⟩, h.between hp hp hi hp,
    gramEndpoint_margins _ _ _, gramEndpoint_mixed A P g (by decide) (by decide)⟩

end TMO
