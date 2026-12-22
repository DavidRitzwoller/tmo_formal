/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.FourRows.GramEntryRectangle
public import TMO.Regret.FeasibleTransfer.FourRows.UnitPairGeometry
public import TMO.Regret.FeasibleTransfer.FourRows.Rectangles.PairRectangleRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-row transfer of thresholded Gram covariances
-/

@[expose] public section
open Matrix Real
open ELU
namespace TMO

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ} {i j k l : I}
  {A P : Matrix I I ℝ} {a t r : ℝ}

theorem GramRemoval.cross (h : GramRemoval A P ![i, j, k, l] r)
    {X Y : Matrix I I ℝ} (hx : X = P ∨ X = 1) (hy : Y = P ∨ Y = 1) :
    NearCross (A.submatrix ![i,j] ![k,l]) ((X * A * Yᵀ).submatrix ![i,j] ![k,l]) (3 * r) :=
  fun u v ↦ TMO.RemovalBound.selected (h.pairs.2.2 u v) hx hy

/-- A correction at position p uses just the two row labels selected by p. -/
noncomputable def gramEntries (w : Fin d → ℝ) (δ : ℝ) (A P : Matrix I I ℝ)
    (i j k l : I) :=
  ∑ p : Fin 2 × Fin 2, gramEntryRectangle w δ A P p (![i,j] p.1) (![k,l] p.2)

theorem GramRemoval.rectangle (h : GramRemoval A P ![i, j, k, l] r)
    (s : PairScale a t (3 * r)) (hd : 1 ≤ d) (ha : A.PosSemidef) (hu : ∀ i, A i i = 1)
    (hl : SpectralLower (pairedCov (A.submatrix ![i, j] ![i, j])
      (A.submatrix ![k, l] ![k, l]) (A.submatrix ![i, j] ![k, l])) (4 * a))
    (w : Fin d → ℝ) (δ : ℝ) :
    |gramDifference w δ A P ![i,j,k,l] - gramEntries w δ A P i j k l| ≤
      pairRectangleFactor a t * d *
        ((quadCross (fun u v ↦ |A u v|) i j k l + 3 * r) *
          (|A i j| + |A k l| + 3 * r) + quadInteraction (fun u v ↦ |A u v|) i j k l) * (3 * r) := by
  have b := unit_pair_base hu hl
  have hx := h.cross (X := P) (Y := P) (.inl rfl) (.inl rfl)
  have hy := h.cross (X := P) (Y := 1) (.inl rfl) (.inr rfl)
  have hz := h.cross (X := 1) (Y := P) (.inr rfl) (.inl rfl)
  rw [transpose_one, Matrix.mul_one] at hy
  rw [Matrix.one_mul] at hz
  have hm := measurableSet_weightedGramEvent w δ (0 : Fin 2) 1
  have he := rowSignInvariant_weightedGramEvent w δ (0 : Fin 2) 1
  have hp : (P * A * Pᵀ).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (ha.mul_mul_conjTranspose_same _).1
  have hm' := add_nonneg (abs_nonneg (A i j)) (abs_nonneg (A k l))
  have hr := b.rectangle s hx hy hz hm hm he he hm'
    (fun u v ↦ (unit_pair_near ha.1 hu i j u v).trans (le_add_of_nonneg_right (abs_nonneg _)))
    (fun u v ↦ (unit_pair_near ha.1 hu k l u v).trans (le_add_of_nonneg_left (abs_nonneg _)))
    (hp.submatrix ![i,j]) (hp.submatrix ![k,l])
    (fun u v ↦ (h.pairs.1 u v).fitted) (fun u v ↦ (h.pairs.2.1 u v).fitted)
  rw [Fintype.card_fin] at hr
  obtain ⟨hq, he'⟩ := b.limits s
  have hb := hr.trans (pairRectangleBound_le s hd hm' hq he')
  rw [crossSize_two, crossInteraction_two] at hb
  rw [gramDifference_rectangle ha]
  exact hb

end TMO
