/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Variance.ConditionalVariance.SupportedPairs.FourRowBounds
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.SingleMarginChange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Near-identity margins and one cross entry

These bounds verify `eq: feasible class fourth endpoint inputs` and
the one-entry covariance domains used in the fourth class.
-/

@[expose] public section
open ELU Matrix
namespace TMO

variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)
  {i j k l : Fin n} {r x : ℝ}

/-- The two diagonal blocks of a null pair differ from the identity
only by centering and the local perturbation. -/
def Model.nullMargin (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ u v, |A u v - (1 : Matrix (Fin 2) (Fin 2) ℝ) u v| ≤ M.D + r

theorem Model.nullMargin_identity (hr : 0 ≤ r) : M.nullMargin r 1 := by
  intro u v
  simpa using add_nonneg M.D_pos.le hr

theorem Model.centered_nullMargin (hn : M.units.mat i j = 0) (hr : 0 ≤ r) :
    M.nullMargin r (pairMargin M.centeredCov i j) := by
  have hs : M.units.mat j i = 0 := (show M.units.mat j i = M.units.mat i j from
    M.units.psd.1.apply i j).trans hn
  have he : pairMargin M.units.mat i j = 1 := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [pairMargin, M.units.diagonal, hn, hs]
  intro u v
  rw [← he]
  exact (M.centered_error _ _).trans (le_add_of_nonneg_right hr)

theorem Model.perturbed_nullMargin (hn : M.units.mat i j = 0)
    {A : Matrix (Fin 2) (Fin 2) ℝ}
    (he : ∀ u v, |A u v - pairMargin M.centeredCov i j u v| ≤ r) :
    M.nullMargin r A := by
  intro u v
  have hh := M.centered_nullMargin hn (le_refl 0) u v
  rw [add_zero] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add (he u v) hh).trans_eq (add_comm _ _))

theorem Model.centered_cross_gap (h : VarianceRegime M) (hij : i ≠ j) :
    3 * b.c / 4 ≤ 1 - |M.centeredCov i j| := by
  have ht := abs_sub_le (M.centeredCov i j) (M.units.mat i j) 0
  rw [sub_zero, sub_zero] at ht
  have he : |M.centeredCov i j - M.units.mat i j| ≤ M.D := M.centered_error i j
  linarith only [ht,he,h.gap,b.lower,M.units.abs_le_off hij]

theorem four_cross_ne (hd : fourDistinct i j k l) (u v : Fin 2) :
    ![i,j] u ≠ ![k,l] v := by
  obtain ⟨_,_,hik,hil,hjk,hjl⟩ := hd
  fin_cases u <;> fin_cases v <;> assumption

theorem Model.single_cross_gap (h : VarianceRegime M) (hij : i ≠ j)
    (hx : |x - M.centeredCov i j| ≤ b.clipRadius) : 13 * b.c / 16 ≤ 1 - |x| := by
  have ht := abs_sub_le (M.centeredCov i j) (M.units.mat i j) 0
  have hu := abs_sub_le x (M.centeredCov i j) 0
  simp only [sub_zero] at ht hu
  have he : |M.centeredCov i j - M.units.mat i j| ≤ M.D := M.centered_error i j
  have hv := hx.trans (min_le_left (b.c / 64) (1 / 128))
  linarith only [ht,hu,he,h.gap,b.lower,M.units.abs_le_off hij,hv]

theorem Model.single_domain (h : VarianceRegime M) (u v : Fin 2)
    (hr : 0 ≤ r) (hs : r ≤ b.clipRadius) (hx : 13 * b.c / 16 ≤ 1 - |x|)
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hl : M.nullMargin r A) (hm : M.nullMargin r B) :
    CrossDomain A B (Matrix.single u v x) (b.c / 4) (1 + b.c / 256) := by
  have hc := b.lower
  have he := hs.trans (min_le_left (b.c / 64) (1 / 128))
  have hp : SpectralLower (pairedCov A B (Matrix.single u v x)) (b.c / 4) := by
    refine (paired_single_lower u v x).perturb (pairedCov_hermitian ha hb _)
      (add_nonneg M.D_pos.le hr) ?_ ?_
    · rintro (p|p) (q|q)
      · exact hl p q
      · simpa [pairedCov] using add_nonneg M.D_pos.le hr
      · simpa [pairedCov] using add_nonneg M.D_pos.le hr
      · exact hm p q
    · norm_num
      linarith only [h.gap,hx,he]
  refine hp.crossDomain (by linarith) (by norm_num : (0 : ℝ) ≤ 2) ?_ ?_
  · intro p q
    rw [Matrix.single_apply]
    split
    · linarith
    · norm_num
  · norm_num
    linarith

theorem Model.margin_radius (h : VarianceRegime M) (hr : r ≤ b.clipRadius) :
    2 * ((M.D + r) / (b.c / 2)) ≤ 3 / 4 := by
  rw [← mul_div_assoc, div_le_iff₀ (div_pos b.lower (by norm_num))]
  linarith only [h.gap, hr.trans (min_le_left (b.c / 64) (1 / 128)), b.lower]

end TMO
