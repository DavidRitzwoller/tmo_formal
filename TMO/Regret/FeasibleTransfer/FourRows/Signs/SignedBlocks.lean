/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.SignedEventChange
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.CrossEstimates
import Mathlib.Tactic.Linarith

/-!
# Signed decompositions of a Gaussian cross block
-/

@[expose] public section
open MeasureTheory Matrix Finset
open ELU
namespace TMO

variable {I J H K : Type*} [Fintype I] [Fintype J] [Fintype H] [Fintype K]
  [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℝ} {B : Matrix J J ℝ} {R : Matrix I J ℝ}
  {U V : K → Matrix I J ℝ} {S T : H → Matrix I J ℝ} {σ : H → K → ℝ}
  {b : K → ℝ} {c t e : ℝ}

/-- Two admissible cross blocks on the same ray. -/
structure CrossRay (A : Matrix I I ℝ) (B : Matrix J J ℝ) (R : Matrix I J ℝ) (t : ℝ) :
    Prop where
  base : (pairedCov A B R).PosSemidef
  enlarged : (pairedCov A B (t • R)).PosSemidef

omit [DecidableEq I] [DecidableEq J] in
theorem CrossDomain.ray (h : CrossDomain A B R c t) (hc : 0 < c) : CrossRay A B R t :=
  ⟨(h.lower.posDef hc).posSemidef,h.enlarged⟩

/-- The signs act on the individual components. Only the base and the
enlarged covariance are required for each signed sum. -/
structure SignedBlocks (A : Matrix I I ℝ) (B : Matrix J J ℝ) (t : ℝ) (σ : H → K → ℝ)
    (S : H → Matrix I J ℝ) (U : K → Matrix I J ℝ) (b : K → ℝ) : Prop where
  sum : ∀ i, S i = ∑ k, σ i k • U k
  total : ∀ i, CrossRay A B (S i) t
  part : ∀ k, CrossRay A B (U k) t
  size : ∀ k, EuclideanBound (U k) (b k)

variable [DecidableEq K] (D : Type*) [Fintype D] [DecidableEq D]

theorem SignedBlocks.words (h : SignedBlocks A B t σ S U b) (hs : OrthogonalSigns σ)
    (P : Whitening A c) (Q : Whitening B c) (hc : 0 < c) (ht : 0 < t)
    (hb : ∀ k, 0 ≤ b k) (i : H) :
    WordComponents (standardCross D P Q (S i))
      (fun k ↦ σ i k • standardCross D P Q (U k)) t⁻¹
      (fun k ↦ b k / c) (fun k ↦ ((∑ l, b l) - b k) / c) := by
  have h1 (k) : |σ i k| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs.square, Real.sqrt_one]
  have h2 (k) : EuclideanBound (σ i k • U k) (b k) := by
    simpa only [h1, one_mul] using (h.size k).smul (σ i k)
  refine ⟨standardCross_strict D P Q ht (h.total i).enlarged, ?_, ?_, ?_, ?_⟩
  · rw [h.sum, standardCross_sum]
    simp only [standardCross_smul]
  · intro k
    simpa only [h1, one_mul] using
      (standardCross_strict D P Q ht (h.part k).enlarged).smul (σ i k)
  · intro k
    rw [← standardCross_smul]
    exact standardCross_bound D P Q hc (h2 k)
  · intro k
    rw [← standardCross_smul, ← standardCross_sub]
    exact standardCross_bound D P Q hc (EuclideanBound.omit_component (h.sum i) hb h2 k)

theorem SignedBlocks.standardize (h : SignedBlocks A B t σ S U b)
    (g : SignedBlocks A B t σ T V b) (hs : OrthogonalSigns σ)
    (P : Whitening A c) (Q : Whitening B c) (hc : 0 < c) (ht : 1 < t)
    (hb : ∀ k, 0 ≤ b k) (he : 0 ≤ e) (hd : ∀ i, EuclideanBound (S i - T i) e) :
    SignedComponents σ (fun i ↦ standardCross D P Q (S i)) (fun i ↦ standardCross D P Q (T i))
      (fun k ↦ standardCross D P Q (U k)) (fun k ↦ standardCross D P Q (V k))
      t⁻¹ (e / c) (fun k ↦ b k / c) (fun k ↦ ((∑ l, b l) - b k) / c) := by
  have hp := zero_lt_one.trans ht
  refine ⟨hs, h.words D hs P Q hc hp hb, g.words D hs P Q hc hp hb, ?_, (inv_pos.mpr hp).le,
    inv_lt_one_of_one_lt₀ ht, div_nonneg he hc.le, fun k ↦ div_nonneg (hb k) hc.le,
    fun k ↦ div_nonneg (sub_nonneg.mpr (single_le_sum (fun i _ ↦ hb i) (mem_univ k))) hc.le⟩
  intro i
  rw [← standardCross_sub]
  exact standardCross_bound D P Q hc (hd i)

end TMO
