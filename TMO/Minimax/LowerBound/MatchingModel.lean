/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.MinimaxRisk
public import TMO.Minimax.MatchingExperiment.RestrictedExperiment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The matching subfamily in the proof of Theorem 4.2

The outcome covariance is the identity. The unit covariance is a
weighted sum of independent matching layers added to the identity.
Every fixed value of the common means is allowed. In the odd case
we observe all but one vertex of an even matching experiment.
-/

@[expose] public section
open ELU MeasureTheory Finset
namespace TMO

variable {b : Bounds} {s n N d : ℕ} {R S : Type*} {θ : ℝ}

/-- The outcome factor in the matching construction. -/
noncomputable def Correlation.identity (m : ℕ) (hl : b.c ≤ 1) (hu : 1 ≤ b.C) :
    Correlation b m where
  mat := 1
  psd := Matrix.PosSemidef.one
  diagonal := by simp
  lower := by
    intro x
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq,
      mem_univ, ite_true, ← sq]
    exact mul_le_of_le_one_left (sum_nonneg fun _ _ ↦ sq_nonneg _) hl
  upper := by
    intro x
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq,
      mem_univ, ite_true, ← sq]
    exact le_mul_of_one_le_left (sum_nonneg fun _ _ ↦ sq_nonneg _) hu

variable (f : Fin n ↪ Fin N) (w : Fin s → ℝ) (v : Fin s → Pairing R (Fin N))

/-- Bounds in `eq: matching covariance conditioning` including restriction. -/
noncomputable def matchingUnits (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1)
    (hθ : 0 ≤ θ) (hl : b.c ≤ 1 - s * θ) (hu : 1 + s * θ ≤ b.C) : Correlation b n where
  mat := restrictedMatchingCov f θ w v
  psd := (matchingCov_psd hθ (by rw [Fintype.card_fin]; linarith [b.lower]) hw v).submatrix f
  diagonal := restrictedMatchingCov_diag f θ w v
  lower := by
    intro x
    apply le_trans _ ((restrictedMatchingCov_lower f θ w v hθ hw).bound x)
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hl (sum_nonneg fun _ _ ↦ sq_nonneg _)
  upper := by
    intro x
    apply (restrictedMatchingCov_upper f θ w v hθ hw x).trans
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hu (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The target is at least the independent target. Every row has
absolute sum at most the common upper bound. -/
theorem matching_balance (hN : N ≤ n + 1) (hn : 2 ≤ n)
    (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1) (hθ : 0 ≤ θ) (hu : 1 + s * θ ≤ b.C)
    (i : Fin n) :
    (∑ k, |restrictedMatchingCov f θ w v i k|) / (n : ℝ) ≤
      b.C * ((∑ k, ∑ l, restrictedMatchingCov f θ w v k l) / (n : ℝ) ^ 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN' : (N : ℝ) ≤ n + 1 := by exact_mod_cast hN
  have hp : 0 ≤ 2 * (n : ℝ) - N := by linarith
  have hw' : 0 ≤ ∑ j, w j := sum_nonneg fun j _ ↦ (hw j).1
  have hr := restrictedMatchingCov_row f θ w v hθ hw i
  rw [Fintype.card_fin] at hr
  rw [restrictedMatchingCov_total _ _ _ _ hN]
  calc
    _ ≤ b.C / n := div_le_div_of_nonneg_right (hr.trans hu) hn0.le
    _ = b.C * ((n : ℝ) / n ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
      b.upper.le

/-- Each parameter itself is a Gaussian mean model. Averaging over
the means is used only for the testing comparison. -/
noncomputable def matchingModel (hN : N ≤ n + 1) (hs : 1 ≤ s) (hs' : s < n - 1)
    {x : S → ℝ} (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    (hθ : 0 ≤ θ) (hl : b.c ≤ 1 - s * θ) (hu : 1 + s * θ ≤ b.C)
    (q : MatchingPoint (Fin s) R S (Fin (d + 1)) N) : Model b n d s :=
  let hw : ∀ j, (x ∘ q.1.1) j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ hx (q.1.1 j)
  let U := matchingUnits f (x ∘ q.1.1) q.1.2 hw hθ hl hu
  let h₀ : 0 ≤ s * θ := by positivity
  { P := restrictedMatchingLaw f θ x q
    gaussian := shiftedArrayLaw_gaussian U.psd q.2
    mean := q.2
    mean_eq := shiftedArrayLaw_mean U.psd q.2
    units := U
    outcomes := Correlation.identity (d + 1) (by linarith) (by linarith)
    proportional := shiftedArrayLaw_cov U.psd q.2
    sparsity_pos := hs
    sparsity_lt := hs'
    sparse := fun i ↦ (restrictedMatchingCov_sparse f θ (x ∘ q.1.1) q.1.2 i).trans_eq
      (Fintype.card_fin s)
    balance := matching_balance f (x ∘ q.1.1) q.1.2 hN (by omega) hw hθ hu }

end TMO
