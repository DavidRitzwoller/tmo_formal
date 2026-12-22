/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Permutations.UniformMatching
public import ELU.Algebra.Permutations.PermutationCoefficient

/-!
# Uniform perfect matching coefficients

Condition on a labeling and shuffle the right endpoints. Averaging over
all labelings restores the original law. The word coefficient bound
therefore applies to the matching form for any number of edges.
-/

@[expose] public section
open Equiv Finset Real
open scoped BigOperators
open ELU
namespace TMO

variable {R I D : Type*}

def pairLeft (e : Pairing R I) : (R × D) ↪ (D × I) where
  toFun x := (x.2, e (.inl x.1))
  inj' := by
    rintro ⟨_, _⟩ ⟨_, _⟩
    simp [and_comm]

def pairRight (e : Pairing R I) : (R × D) ↪ (D × I) where
  toFun x := (x.2, e (.inr x.1))
  inj' := by
    rintro ⟨_, _⟩ ⟨_, _⟩
    simp [and_comm]

variable [Fintype I] [Fintype D] [DecidableEq I]
  (R : Type*) [Fintype R] [LinearOrder R] (j : ℕ)

theorem matchForm_shuffle (t : D × I → ℝ) (σ : Perm R) :
    (𝔼 e : Pairing R I, permutationPair (t ∘ pairLeft e) (t ∘ pairRight e) σ ^ j) =
      𝔼 e : Pairing R I, matchForm e t ^ j := by
  apply Fintype.expect_equiv (equivCongr (Equiv.sumCongr (.refl R) σ.symm) (.refl I))
  intro e
  rfl

variable [DecidableEq D]

noncomputable def matchCoeff : WordSpace (D × I) (j + j) →ₗ[ℝ] ℝ where
  toFun u := 𝔼 e : Pairing R I, permutationCoeff (pairLeft e) (pairRight e) j u
  map_add' u v := by simp only [map_add, expect_add_distrib]
  map_smul' c u := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_expect]

theorem matchCoeff_pure (t : D × I → ℝ) :
    matchCoeff R j (purePower t (j + j)) =
      (𝔼 e : Pairing R I, matchForm e t ^ j) / j.factorial := by
  simp only [matchCoeff, LinearMap.coe_mk, AddHom.coe_mk, permutationCoeff_pure,
    div_eq_mul_inv, ← expect_mul]
  rw [expect_comm]
  simp only [matchForm_shuffle, Fintype.expect_const]

theorem matchCoeff_bound [Nonempty (Pairing R I)] (u : WordSpace (D × I) (j + j)) :
    |matchCoeff R j u| ≤ (√(8 * Fintype.card D)) ^ j * ‖u‖ :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty fun e _ ↦
    permutationCoeff_bound (pairLeft e) (pairRight e) j u)

end TMO
