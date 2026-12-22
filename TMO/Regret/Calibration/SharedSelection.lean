/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.Calibration.BankLevels
public import TMO.Regret.SelectionComparison.AnchorCounts
public import ELU.Probability.Gaussian.GramMatrices.Tails.GaussianGramRate
public import ELU.Probability.Gaussian.GramMatrices.Tails.SharedGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint selections for two pairs with a common row
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Filter Real Matrix
open scoped Topology
namespace TMO
variable {b : Bounds} {n d s g : ℕ} {T : Type*} {A : ModelArray b T} {l : Filter T}

/-- The independent three-row comparison in
`eq: fixed bank independent shared index probability`. -/
theorem Model.shared_population (M : Model b n d s) (δ : ℝ) (i j k : Fin n)
    (hij : M.units.mat i j = 0) (hik : M.units.mat i k = 0) (hjk : M.units.mat j k = 0) :
    M.P.real (M.populationEvent δ i j ∩ M.populationEvent δ i k) ≤
      2 * M.H (√2 * δ) 1 0 := by
  obtain ⟨G,hg,-,he⟩ := M.population_regression.1.weighted_gram M.aux_posDef
  have hx (Y : Data n d) (r : Fin n) : oracleScreen (M.populationOracle Y) i r =
      (∑ a, M.θ a * (G Y a i * G Y a r)) / d :=
    congrArg (fun t : ℝ ↦ t / d) (he Y i r)
  unfold Model.populationEvent
  simp_rw [hx]
  exact hg.shared_gram_tail M.θ i j k (M.units.diagonal _) (M.units.diagonal _)
    (M.units.diagonal _) hij hik hjk ((show M.units.mat k j = M.units.mat j k from
      M.units.psd.1.apply j k).trans hjk) δ

/-- Includes the reference tail and the rotated threshold. -/
theorem RegretRates.bank_log_rate (h : RegretRates A l) (G : Grid g) (j : Fin g)
    {κ : ℝ} (hk : 0 < κ) :
    LogRate l (fun t ↦ (A.law t).H (κ * (A.law t).thresholdAt G j) 1 0)
      (fun t ↦ log (A.law t).V⁻¹) (κ ^ 2 * G.η j) := by
  have hη := (G.range j).1
  rw [show κ ^ 2 * G.η j = (κ * √(2 * G.η j)) ^ 2 / 2 by
    rw [mul_pow, sq_sqrt (by positivity)]; ring]
  refine gaussianGramTail_rate (w := fun t ↦ (A.law t).θ) (K := b.C / b.c)
    h.toGrowth.log_target h.endpointRates.moderate (by positivity) (h.bank_level G j κ) ?_
  filter_upwards [h.bankRegime] with t hb
  exact ⟨(A.law t).θ_sq_pos hb.outcomes,(A.law t).θ_normalized⟩

/-- Displays `eq: fixed bank shared index moderate deviations` and
`eq: fixed bank shared row screening comparison` on the mutually null triples.
The count argument charges every other triple to a nonzero edge. -/
theorem RegretRates.shared_selection (h : RegretRates A l) (G : Grid g) {α : ℝ} (ha : 0 < α) :
    ∀ᶠ t in l, ∀ r,
      let M := A.law t
      let δ := M.thresholdAt G r
      ∀ i j k, M.units.mat i j = 0 → M.units.mat i k = 0 → M.units.mat j k = 0 →
        M.P.real (M.populationEvent δ i j ∩ M.populationEvent δ i k) ≤
          M.H δ 1 0 * √(M.H δ 1 0) ∧ √(M.H δ 1 0) ≤ α := by
  apply eventually_all.mpr
  intro r
  have hp := h.bank_log_rate G r zero_lt_one
  have hq := h.bank_log_rate G r (by positivity : 0 < √2)
  simp only [one_mul, one_pow] at hp
  rw [sq_sqrt (by norm_num)] at hq
  have hv := h.toGrowth.log_target
  have hη := (G.range r).1
  have ht := (hp.tendsto_zero hv hη).sqrt
  rw [sqrt_zero] at ht
  filter_upwards [hp.double_le_mul_sqrt hq hv hη, ht.eventually (gt_mem_nhds ha)]
    with t he hs
  intro M δ i j k hij hik hjk
  exact ⟨(M.shared_population δ i j k hij hik hjk).trans he, hs.le⟩

end TMO
