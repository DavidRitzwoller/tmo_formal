/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.ThreeRowBlock
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedEvents
public import ELU.Probability.Gaussian.Comparison.GramCovarianceContraction
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.SpectralLower
import Mathlib.Tactic.FinCases

/-!
# The ordered four-row covariance block

The row labels follow the pair order in the third and fourth parts of
the proof of the conditional variance approximation. Distinctness is
needed for the lower bound but not for the covariance identity.
-/

@[expose] public section
open ELU Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- The event on either pair of rows. -/
noncomputable def Model.pairEvent (δ : ℝ) : Set (Fin d → Fin 2 → ℝ) :=
  weightedGramEvent M.θ δ 0 1

theorem Model.measurable_pairEvent (δ : ℝ) : MeasurableSet (M.pairEvent δ) :=
  measurableSet_weightedGramEvent _ _ _ _

theorem Model.pairEvent_sign (δ : ℝ) : RowSignInvariant (M.pairEvent δ) :=
  rowSignInvariant_weightedGramEvent _ _ _ _

theorem Model.pairEvent_even (δ : ℝ) (x : Fin d → Fin 2 → ℝ) :
    -x ∈ M.pairEvent δ ↔ x ∈ M.pairEvent δ :=
  weightedGramEvent_even _ _ _ _ x

/-- Row labels of the left and right pairs in the local index set. -/
def fourLabels (i j k l : Fin n) : Fin 2 ⊕ Fin 2 → pairRows i j k l :=
  Sum.elim ![⟨i, by simp [pairRows]⟩, ⟨j, by simp [pairRows]⟩]
    ![⟨k, by simp [pairRows]⟩, ⟨l, by simp [pairRows]⟩]

theorem fourLabels_val (i j k l : Fin n) :
    (∀ p, (fourLabels i j k l (.inl p)).val = ![i,j] p) ∧
    (∀ q, (fourLabels i j k l (.inr q)).val = ![k,l] q) := by
  constructor <;> intro p <;> fin_cases p <;> rfl

theorem fourLabels_injective {i j k l : Fin n} (hd : fourDistinct i j k l) :
    Function.Injective (fourLabels i j k l) := by
  obtain ⟨hij,hkl,hik,hil,hjk,hjl⟩ := hd
  rintro (u|u) (v|v) h
  all_goals
    have he := congrArg Subtype.val h
    fin_cases u <;> fin_cases v <;> simp [fourLabels] at he ⊢ <;> grind

/-- An individual diagonal block. -/
abbrev pairMargin (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :=
  A.submatrix ![i,j] ![i,j]

/-- The block of cross covariances between the two pairs. -/
abbrev pairCross (A : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :=
  A.submatrix ![i,j] ![k,l]

noncomputable abbrev fourBlock (A : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :=
  pairedCov (pairMargin A i j) (pairMargin A k l) (pairCross A i j k l)

theorem fourBlock_eq {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsHermitian) (i j k l : Fin n) :
    (pairBlock A i j k l).submatrix (fourLabels i j k l) (fourLabels i j k l) =
      fourBlock A i j k l := by
  obtain ⟨hl,hr⟩ := fourLabels_val i j k l
  ext (u|u) (v|v) <;>
    simp only [pairBlock, fourBlock, pairedCov, pairMargin, pairCross, submatrix_apply,
      hl, hr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, transpose_apply]
  exact ha.apply _ _

theorem Model.Ψ_paired {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsHermitian)
    (δ : ℝ) (i j k l : Fin n) (hp : (pairBlock A i j k l).PosSemidef) :
    M.Ψ A δ i j k l = pairedEventCov (pairMargin A i j) (pairMargin A k l)
      (pairCross A i j k l) (M.pairEvent δ) (M.pairEvent δ) := by
  have ht := weightedGramCov_submatrix hp (fourLabels i j k l) M.θ δ
    (.inl 0) (.inl 1) (.inr 0) (.inr 1)
  rw [fourBlock_eq ha] at ht
  exact ht.symm

theorem Model.centered_four_lower (h : VarianceRegime M) {i j k l : Fin n}
    (hd : fourDistinct i j k l) : SpectralLower (fourBlock M.centeredCov i j k l) (b.c / 2) := by
  have hu : SpectralLower (pairBlock M.centeredCov i j k l) (b.c / 2) :=
    ⟨M.centered_psd.1.submatrix _, M.pairBlock_centered_lower h i j k l⟩
  rw [← fourBlock_eq M.centered_psd.1]
  exact hu.principal (fourLabels_injective hd)

end TMO
