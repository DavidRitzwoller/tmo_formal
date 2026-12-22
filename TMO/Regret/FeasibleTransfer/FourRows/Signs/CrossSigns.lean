/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.Signs.SignedBlocks
public import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.GramSign
public import ELU.Algebra.Matrices.CovarianceEntries
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedLower
public import ELU.Algebra.Matrices.LayerCovariance
import Mathlib.Tactic.Ring

/-!
# Independent row signs on the two sides of a cross block
-/

@[expose] public section
open MeasureTheory Matrix Real
open ELU
namespace TMO

variable {I J D : Type*} [DecidableEq I] [DecidableEq J]
  {s : I → ℝ} {u : J → ℝ} {R : Matrix I J ℝ} {t : ℝ}

def signCross (s : I → ℝ) (u : J → ℝ) (R : Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ s i * R i j * u j

theorem signCross_cov (hs : ∀ i, s i ^ 2 = 1) (hu : ∀ i, u i ^ 2 = 1)
    (R : Matrix I J ℝ) :
    pairedCov 1 1 (signCross s u R) =
      signCov (Sum.elim s u) (pairedCov 1 1 R) := by
  ext (i|i) (j|j)
  · exact (signRows_identity hs i j).symm
  · rfl
  · change s j * R j i * u i = u i * R j i * s j
    ring
  · exact (signRows_identity hu i j).symm

theorem CrossRay.sign [Finite I] [Finite J] (h : CrossRay 1 1 R t)
    (hs : ∀ i, s i ^ 2 = 1) (hu : ∀ i, u i ^ 2 = 1) :
    CrossRay 1 1 (signCross s u R) t := by
  have he : t • signCross s u R = signCross s u (t • R) := by
    ext i j
    simp [signCross]
    ring
  constructor
  · rw [signCross_cov hs hu]
    exact signCov_psd _ h.base
  · rw [he, signCross_cov hs hu]
    exact signCov_psd _ h.enlarged

theorem paired_single_psd [Finite I] [Finite J] (h : (pairedCov 1 1 R).PosSemidef) (i : I) (j : J) :
    (pairedCov (1 : Matrix I I ℝ) (1 : Matrix J J ℝ) (Matrix.single i j (R i j))).PosSemidef := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  have hu : |R i j| ≤ 1 := by
    simpa [pairedCov] using covariance_abs_le_diagonal_avg h (.inl i) (.inr j)
  simpa using (paired_single_lower i j (R i j)).sub_identity_psd (sub_nonneg.mpr hu)

theorem CrossRay.single [Finite I] [Finite J] (h : CrossRay 1 1 R t) (i : I) (j : J) :
    CrossRay 1 1 (Matrix.single i j (R i j)) t := by
  refine ⟨paired_single_psd h.base i j, ?_⟩
  rw [Matrix.smul_single]
  exact paired_single_psd h.enlarged i j

variable [Fintype I] [Fintype J]

theorem pairedEventCov_sign [Fintype D] {E : Set (D → I → ℝ)} {F : Set (D → J → ℝ)}
    (ha : (pairedCov 1 1 R).PosSemidef) (hm : MeasurableSet E) (hn : MeasurableSet F)
    (he : RowSignInvariant E) (hf : RowSignInvariant F)
    (hs : ∀ i, s i ^ 2 = 1) (hu : ∀ i, u i ^ 2 = 1) :
    pairedEventCov 1 1 (signCross s u R) E F = pairedEventCov 1 1 R E F := by
  classical
  let v := Sum.elim s u
  have hx := (gaussianArray_id D ha).rows (diagonal v)
  have h0 : (fun x : D → I ⊕ J → ℝ ↦ mixRows (diagonal v) (id x)) = signRows v := by
    funext x j i
    simp [mixRows, signRows, diagonal_apply]
  rw [h0, ← signCov_eq, ← signCross_cov hs hu] at hx
  have hp : (pairedCov 1 1 (signCross s u R)).PosSemidef := by
    rw [signCross_cov hs hu]
    exact signCov_psd _ ha
  rw [hx.pairedEventCov_eq hp hm hn, pairedEventCov]
  congr 1
  · ext x
    exact he s hs (fun d i ↦ x d (.inl i))
  · ext x
    exact hf u hu (fun d i ↦ x d (.inr i))

end TMO
