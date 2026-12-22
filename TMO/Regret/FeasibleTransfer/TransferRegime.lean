/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.TransferBlock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditions for comparing the two screens

The small threshold and the exponential bound for a diagonal entry
both follow from the logarithmic term in the regret rate. They do
not impose further restrictions on the array.
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Finset Real Filter
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s g : ℕ} {M : Model b n d s}
  {T : Type*} {A : ModelArray b T} {l : Filter T}

theorem Model.aux_trace_lower (M : Model b n d s) :
    d * b.c ≤ ∑ j, M.auxCov j j := by
  rw [← sum_eigenvalues M.aux_posDef.1]
  simpa [Model.θ] using sum_le_sum (s := univ) (fun j _ ↦ (M.θ_bounds j).1)

structure TransferRegime (M : Model b n d s) : Prop extends BankRegime M where
  variance : VarianceRegime M
  smallTail : exp (-(d * b.c / (16 * b.C))) ≤ M.V ^ 2

theorem TransferRegime.withPrimary (h : TransferRegime M) (j : Fin (d + 1)) :
    TransferRegime (M.withPrimary j) :=
  ⟨h.toBankRegime.withPrimary j, h.variance.withPrimary j, h.smallTail⟩

theorem TransferRegime.trace_tail (h : TransferRegime M) :
    exp (-((∑ j, M.auxCov j j) / (16 * b.C))) ≤ M.V ^ 2 := by
  have := b.upper
  exact (exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_right M.aux_trace_lower (by positivity)))).trans h.smallTail

theorem RegretRates.transferRegime (h : RegretRates A l) :
    ∀ᶠ t in l, TransferRegime (A.law t) := by
  have := b.upper
  have := b.lower
  have hm := h.endpointRates.moderate.eventually
    (gt_mem_nhds (show (0 : ℝ) < b.c / (32 * b.C) by positivity))
  filter_upwards [h.bankRegime, (h.biasRates (η := 0) le_rfl).variance_regime zero_le_one,
    hm] with t hb hv he
  refine ⟨hb, hv, ?_⟩
  have hd : (0 : ℝ) < A.d t := by exact_mod_cast hb.outcomes
  have hf := (div_lt_div_iff₀ hd (by positivity : 0 < 32 * b.C)).mp he
  rw [← (A.law t).inverse_log_exp, sq, ← exp_add, exp_le_exp]
  have ht : 2 * log (A.law t).V⁻¹ ≤ A.d t * b.c / (16 * b.C) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hf]
  linarith

theorem RegretRates.transferReady (h : RegretRates A l) (G : Grid g) :
    ∀ᶠ t in l, ∀ j k, TransferRegime ((A.law t).withPrimary j) ∧
      (A.law t).thresholdAt G k ∈ Set.Icc (0 : ℝ) (b.c / 4) := by
  have := b.lower
  filter_upwards [h.transferRegime, h.threshold_small_of_pos G
    (show 0 < b.c / 4 by positivity)] with t ht hu j k
  exact ⟨ht.withPrimary j, hu k⟩

end TMO
