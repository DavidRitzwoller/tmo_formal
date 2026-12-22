/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.GramPairBlock
public import ELU.Algebra.Matrices.CovarianceEntries
import Mathlib.Tactic.Linarith

/-!
# Geometry of two pairs of unit-variance rows
-/

@[expose] public section
open Matrix
open ELU
namespace TMO

variable {I : Type*} {A : Matrix I I ℝ} {i j k l : I} {a : ℝ}

theorem unit_pair_near (ha : A.IsHermitian) (hd : ∀ i, A i i = 1)
    (i j : I) (u v : Fin 2) :
    |(1 : PairMatrix) u v - A.submatrix ![i, j] ![i, j] u v| ≤ |A i j| := by
  have he : A j i = A i j := ha.apply i j
  fin_cases u <;> fin_cases v <;> simp [hd, he]

theorem unit_pair_base (hd : ∀ i, A i i = 1)
    (h : SpectralLower (pairedCov (A.submatrix ![i, j] ![i, j])
      (A.submatrix ![k, l] ![k, l]) (A.submatrix ![i, j] ![k, l])) (4 * a)) :
    PairBase (A.submatrix ![i, j] ![i, j]) (A.submatrix ![k, l] ![k, l])
      (A.submatrix ![i, j] ![k, l]) a := by
  refine ⟨h, fun u v ↦ ?_⟩
  have hc := covariance_abs_le_of_lower h.hermitian h.bound
    (show (Sum.inl u : Fin 2 ⊕ Fin 2) ≠ Sum.inr v by simp)
  simp only [pairedCov, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
    submatrix_apply, hd] at hc
  norm_num at hc
  exact hc

theorem PairBase.limits {X Y U : PairMatrix} {t e : ℝ} (b : PairBase X Y U a)
    (s : PairScale a t e) : crossSize U ≤ 4 ∧ e ≤ 1 := by
  have h := crossSize_of_entry b.entry
  norm_num at h
  constructor
  · linarith [s.pos]
  · linarith [s.small, b.entry 0 0, abs_nonneg (U 0 0)]

variable [Fintype I] [DecidableEq I] {P : Matrix I I ℝ} {r : ℝ}

theorem GramRemoval.pairs (h : GramRemoval A P ![i, j, k, l] r) :
    (∀ u v, RemovalBound A P (![i, j] u) (![i, j] v) r) ∧
    (∀ u v, RemovalBound A P (![k, l] u) (![k, l] v) r) ∧
    (∀ u v, RemovalBound A P (![i, j] u) (![k, l] v) r) := by
  have h1 (u v : Fin 2) :
      RemovalBound A P (![i, j] u) (![i, j] v) r ∧
      RemovalBound A P (![k, l] u) (![k, l] v) r ∧
      RemovalBound A P (![i, j] u) (![k, l] v) r := by
    have hl (x : Fin 2) : ![i, j, k, l] (pairPositions (.inl x)) = ![i, j] x := by
      fin_cases x <;> rfl
    have hr (x : Fin 2) : ![i, j, k, l] (pairPositions (.inr x)) = ![k, l] x := by
      fin_cases x <;> rfl
    rw [← hl u, ← hl v, ← hr u, ← hr v]
    exact ⟨h _ _, h _ _, h _ _⟩
  exact ⟨fun u v ↦ (h1 u v).1, fun u v ↦ (h1 u v).2.1, fun u v ↦ (h1 u v).2.2⟩

end TMO
