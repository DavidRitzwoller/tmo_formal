/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.BiasApproximation
public import TMO.Regret.Grid.SignedBias
public import TMO.Regret.Grid.RegretRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The positive part of the true bias on the fixed grid

Apply Lemma 4.2 at each endpoint. A single constant covers the finite grid.
-/

@[expose] public section
open Filter Real Finset ELU ProbabilityTheory
namespace TMO
variable {b : Bounds} {n d s g : ℕ} (M : Model b n d s)
  {T : Type*} {A : ModelArray b T} {l : Filter T}

/-- Display `eq: positive bias approximation bound`. -/
theorem RegretRates.positive_bias (h : RegretRates A l) (G : Grid g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in l, ∀ k,
      max 0 ((A.law t).gridBias G k) ≤ (A.law t).V * (K * (A.law t).regretRate) := by
  let := G.nonzero
  have hi (k : Fin g) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in l,
      max 0 ((A.law t).gridBias G k) ≤ (A.law t).V * (K * (A.law t).regretRate) := by
    obtain ⟨K,hK,hb⟩ := bias_approximation_uniform b _ (G.range k).1.le (G.range k).2
    refine ⟨3 * K, by positivity, ?_⟩
    filter_upwards [hb (h.biasRates (G.range k).1.le), h.controls,
      h.outcomes.eventually (eventually_ge_atTop 2)] with t ht hc hd
    let N := A.law t
    have he := ht _ (N.thresholdAt_mem hd G k)
    have hv := N.target_pos
    have hr := N.biasRate_le_regret hc.1 hc.2.1 hc.2.2.2 (G.range k).1.le
    have hn := (N.B_nonpos (h.nonpositive t) (by omega) (N.thresholdAt G k)).2
    have hp := hc.2.2.1
    refine max_le (mul_nonneg hv.le (mul_nonneg (by positivity) hp)) ?_
    rw [abs_div, abs_of_pos hv, div_le_iff₀ hv] at he
    have hle : N.bias (N.thresholdAt G k) ≤
        N.bias (N.thresholdAt G k) - N.B (N.thresholdAt G k) := by
      linarith only [hn]
    exact hle.trans ((le_abs_self _).trans (he.trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hK) hv.le).trans_eq
        (by unfold N; ring))))
  choose K hK hk using hi
  obtain ⟨m,_,hm⟩ := univ.exists_max_image K univ_nonempty
  refine ⟨K m, hK m, ?_⟩
  filter_upwards [eventually_all.mpr hk, h.controls] with t ht hc k
  exact (ht k).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hm k (mem_univ _)) hc.2.2.1) (A.law t).target_pos.le)

/-- The relative RMSE at a fixed index lies between absolute bias and
absolute bias plus standard deviation, after restoring the scale V. -/
theorem Model.gridRisk_bounds (G : Grid g) (k : Fin g) :
    |M.gridBias G k| ≤ M.V * M.gridRisk G k ∧
    M.V * M.gridRisk G k ≤ |M.gridBias G k| +
      √(variance (fun Y ↦ estimate Y 0 (M.thresholdAt G k)) M.P) := by
  unfold gridRisk risk gridBias bias
  rw [mul_div_cancel₀ _ M.target_pos.ne']
  constructor
  · rw [mse_eq_sq_bias_add_variance (M.memLp_estimate _ _), ← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (le_add_of_nonneg_right (variance_nonneg _ _))
  · have ht := abs_rmse_sub_abs_le (M.memLp_estimate 0 (M.thresholdAt G k)) M.V (M.gridBias G k)
    unfold gridBias bias at ht
    rw [sub_self, abs_zero, add_zero] at ht
    exact (sub_le_iff_le_add'.mp (abs_le.mp ht).2)

end TMO
