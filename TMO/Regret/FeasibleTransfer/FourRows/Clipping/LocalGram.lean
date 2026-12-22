/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.GramPairRectangle
public import TMO.Regret.FeasibleTransfer.FourRows.Sums.PositionalRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rowwise bounds for local transformations of a Gram matrix
-/

@[expose] public section
open Matrix
open ELU
namespace TMO

variable {I : Type*} [Fintype I] [DecidableEq I] {c r : ℝ}
  {A P : Matrix I I ℝ} {L : I → ℝ} {i j k l : I}

structure GramLocal (A P : Matrix I I ℝ) (L : I → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  lower : SpectralLower A c
  unit : ∀ i, A i i = 1
  removal : ∀ i k r, L i ≤ r → L k ≤ r → RemovalBound A P i k r

theorem GramLocal.scale (h : GramLocal A P L c) (hr : 0 ≤ r) (he : r ≤ c / 192) :
    PairScale (c / 4) (1 + c / 256) (3 * r) := by
  have := h.pos
  constructor <;> linarith

theorem GramLocal.nonneg (h : GramLocal A P L c) (i : I) : 0 ≤ L i :=
  (abs_nonneg _).trans (h.removal i i _ le_rfl le_rfl).left

theorem GramLocal.gap (h : GramLocal A P L c) (hi : i ≠ j) : |A i j| ≤ 1 - 4 * (c / 4) := by
  have hx := covariance_abs_le_of_lower h.lower.hermitian h.lower.bound hi
  rw [h.unit, h.unit] at hx
  linarith

omit [Fintype I] [DecidableEq I] in
theorem fourDistinct.cross (hd : fourDistinct i j k l) (u v : Fin 2) :
    ![i,j] u ≠ ![k,l] v := by
  obtain ⟨_,_,h1,h2,h3,h4⟩ := hd
  fin_cases u <;> fin_cases v <;> simp [h1,h2,h3,h4]

omit [Fintype I] [DecidableEq I] in
theorem fourDistinct.pairs_injective (hd : fourDistinct i j k l) :
    Function.Injective (Sum.elim ![i,j] ![k,l]) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hd
  rintro (u|u) (v|v) h <;> fin_cases u <;> fin_cases v <;> simp at h ⊢ <;> grind

theorem GramLocal.four_lower (h : GramLocal A P L c) (hd : fourDistinct i j k l) :
    SpectralLower (pairedCov (A.submatrix ![i,j] ![i,j])
      (A.submatrix ![k,l] ![k,l]) (A.submatrix ![i,j] ![k,l])) (4 * (c / 4)) := by
  have he : A.submatrix (Sum.elim ![i,j] ![k,l]) (Sum.elim ![i,j] ![k,l]) =
      pairedCov (A.submatrix ![i,j] ![i,j])
        (A.submatrix ![k,l] ![k,l]) (A.submatrix ![i,j] ![k,l]) := by
    ext (u|u) (v|v) <;>
      simp only [submatrix_apply, pairedCov, Sum.elim_inl, Sum.elim_inr,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        transpose_apply]
    exact h.lower.hermitian.apply _ _
  rw [← he, show 4 * (c / 4) = c by ring]
  exact h.lower.principal (TMO.fourDistinct.pairs_injective hd)


/-- A common bound on the four selected row loads, permitting repeated indices. -/
structure FourLoads (L : I → ℝ) (i j k l : I) (r : ℝ) : Prop where
  left : ∀ u : Fin 2, L (![i,j] u) ≤ r
  right : ∀ u : Fin 2, L (![k,l] u) ≤ r

theorem GramLocal.removed (h : GramLocal A P L c) (hr : FourLoads L i j k l r) :
    GramRemoval A P ![i,j,k,l] r := by
  have he (u : Fin 4) : L (![i,j,k,l] u) ≤ r := by
    fin_cases u
    · exact hr.left 0
    · exact hr.left 1
    · exact hr.right 0
    · exact hr.right 1
  exact fun u v ↦ h.removal _ _ _ (he u) (he v)

end TMO
