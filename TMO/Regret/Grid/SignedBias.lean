/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.Grid.RegretGrid
import ELU.Statistics.Selection.SignedTails
import ELU.Statistics.Selection.GaussianPower
import Mathlib.Tactic.Ring

/-!
# Sign of the Gaussian bias approximation

Use the finite decomposition of a monotone function into nonnegative
increments times upper-tail indicators. This is the first step in the
proof of Theorem 5.1.
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Finset
namespace TMO
variable {b : Bounds} {n d s : ℕ} (M : Model b n d s)

/-- Display `eq: negative bias approx`. -/
theorem Model.B_nonpos (hn : M.NonPositive) (hd : 0 < d) (δ : ℝ) :
    -M.V ≤ M.B δ ∧ M.B δ ≤ 0 := by
  let L := fun p : Fin n × Fin n ↦ M.units.mat p.1 p.2
  let F := fun t : ℝ ↦ gaussianTail δ t (M.v₀ * (1 + t ^ 2)) - gaussianTail δ 0 M.v₀
  have hm : MonotoneOn F (Set.Ici 0) := fun _ hx _ hy hxy ↦
    sub_le_sub (gaussianReal_power_mono δ (M.v₀_pos hd) hx hy hxy) le_rfl
  have htail : ∀ t : ℝ, 0 ≤ t →
      (∑ p, if t ≤ |L p| then L p / (n : ℝ) ^ 2 else 0) ∈ Set.Icc 0 M.V := by
    intro t ht
    simpa only [L, Fintype.sum_prod_type, sum_div, ite_div, zero_div] using hn t ht
  have h := signed_tail_monotone (fun p ↦ abs_nonneg (L p)) htail hm
    (by simp [F]) (fun _ _ ↦ (sub_le_self _ measureReal_nonneg).trans measureReal_le_one)
  have he (i k : Fin n) : F |M.units.mat i k| = M.Q i k δ := by
    unfold F Q gaussianTail
    rw [sq_abs, ← gaussianReal_tail_abs]
  have hb : (∑ p, L p / (n : ℝ) ^ 2 * F |L p|) = M.B δ + M.V := by
    simp only [L, Fintype.sum_prod_type, he, Model.B, Model.V, mul_sub, mul_one,
      sum_sub_distrib, sub_div, sub_add_cancel, div_mul_eq_mul_div, sum_div]
  rw [hb, Set.mem_Icc] at h
  constructor <;> linarith [h.1, h.2]

end TMO
