/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.GramEndpointBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common coefficient for all changes with bounded removed covariance
-/

@[expose] public section
open Matrix Real
open ELU
namespace TMO

variable {d : ℕ} {w : Fin d → ℝ} {c C δ : ℝ} {I : Type*} [Fintype I] [DecidableEq I]

/-- Four endpoint covariances of the two changes of selection indicators. -/
noncomputable def gramDifference (w : Fin d → ℝ) (δ : ℝ) (A P : Matrix I I ℝ) (g : Fin 4 → I) :=
  let f := fun U V ↦ weightedGramCov w δ (gramEndpoint A U V g) 0 1 2 3
  f P P - f P 1 - (f 1 P - f 1 1)

noncomputable def removalCov (A P : Matrix I I ℝ) :=
  (1 - P) * A * ((1 : Matrix I I ℝ) - P)ᵀ

/-- A global bound combining the local expansion with a bound on indicator crossings. -/
noncomputable def sharedCost (c C : ℝ) (d : ℕ) (δ : ℝ) :=
  (rectangleCost (δ * √d) * gramChordConstant c C + sharedGramCost c C (δ * √d)) * d

theorem sharedCost_nonneg (c C : ℝ) (d : ℕ) (δ : ℝ) : 0 ≤ sharedCost c C d δ :=
  mul_nonneg (add_nonneg (mul_nonneg (rectangleCost_nonneg _) (gramChordConstant_nonneg _ _))
    (sharedGramCost_nonneg _ _ _)) (Nat.cast_nonneg _)

theorem sharedGram_transfer (I : Type*) [Fintype I] [DecidableEq I]
    (hd : 128 ≤ d) (hc : 0 < c) (hC : 0 < C)
    (hw : ∀ j, c ≤ w j) (hw' : ∀ j, |w j| ≤ C) (δ : ℝ) :
    ∃ χ : ℝ, |χ| ≤ sharedCost c C d δ ∧
      ∀ {A P : Matrix I I ℝ} {g : Fin 4 → I} {q r F : ℝ},
        A.PosSemidef → 0 ≤ q → (∀ i j, |A (g i) (g j) - sharedReference i j| ≤ q) →
        0 ≤ r → GramRemoval A P g r → 0 ≤ F → |gramDifference w δ A P g| ≤ F * r →
        |gramDifference w δ A P g - removalCov A P (g 0) (g 2) * χ| ≤
          96 * (F + sharedCost c C d δ) * (q * r + r ^ 2) := by
  obtain ⟨χ,hχ,h⟩ := sharedGramCov_change hd hc hC hw hw' δ
  have ht := sharedGramCost_nonneg c C (δ * √d)
  have hu := sharedCost_nonneg c C d δ
  have hχ' : |χ| ≤ sharedCost c C d δ := by
    unfold sharedCost
    rw [← mul_assoc] at hχ
    exact hχ.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht) (by positivity))
  refine ⟨χ,hχ',?_⟩
  intro A P g q r F ha hq h0 hr hg hf hf'
  let K := F + sharedCost c C d δ
  have hK : 0 ≤ K := add_nonneg hf hu
  rcases le_or_gt (q + 6 * r) (1 / 16) with hl | hl
  · have he := hg.shared ha h0
    refine (h (by positivity) (by linarith) hl he).trans ?_
    have hs : sharedGramCost c C (δ * √d) * d ≤ K := by
      have := rectangleCost_nonneg (δ * √d)
      have := gramChordConstant_nonneg c C
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg
        (rectangleCost_nonneg _) (gramChordConstant_nonneg _ _))) (Nat.cast_nonneg d)).trans
        (le_add_of_nonneg_left hf)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
      (by positivity : 0 ≤ q + 6 * r)) (by positivity : 0 ≤ 6 * r)).trans ?_
    change K * _ * _ ≤ 96 * K * _
    linarith only [mul_nonneg hK (mul_nonneg hq hr), mul_nonneg hK (sq_nonneg r)]
  · have hm : |removalCov A P (g 0) (g 2)| ≤ r := (hg 0 2).both
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add hf' (mul_le_mul hm hχ' (abs_nonneg _) hr)).trans ?_
    rw [mul_comm r, ← add_mul]
    change K * r ≤ 96 * K * _
    have hn := mul_le_mul_of_nonneg_right hl.le (mul_nonneg hK hr)
    linarith only [hn, mul_nonneg hK (mul_nonneg hq hr)]

end TMO
