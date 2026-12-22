/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.OracleBank.BankContrast
public import TMO.Regret.OracleBank.BankApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous probability bounds in the population bank
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Filter Real
namespace TMO
variable {b : Bounds} {n d s g : ℕ} {M : Model b n d s} {ε β : ℝ}
  {T : Type*} {A : ModelArray b T} {l : Filter T}

theorem BankRegime.positive_rate (h : BankRegime M) : 0 < M.regretRate :=
  M.target_pos.trans_le h.target_rate

/-- The population contrast and the centered primary oracle fit inside the
comparison rate at every grid point. -/
theorem RegretRates.contrast_probability (h : RegretRates A l) (G : Grid g) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ EventBound (fun t ↦ (A.law t).P) l ε fun t Y ↦ ∀ j,
      let M := A.law t
      let δ := M.thresholdAt G j
      |M.populationEstimate δ Y - M.bankMean δ| + M.bankPenalty δ Y ≤
        M.V * (K * (M.V ^ (G.η j / 2) + M.regretRate)) := by
  let := G.nonzero
  let a (t : T) (j : Fin g) := (A.law t).V *
    ((A.law t).V ^ (G.η j / 2) + (A.law t).regretRate)
  have ht := grid_square_bound (μ := fun t ↦ (A.law t).P) (l := l) (a := a)
    (X := fun t j ↦ (A.law t).contrastEnergy ((A.law t).thresholdAt G j))
    (half_pos he) b.contrastFactor_nonneg (by
      filter_upwards [h.bankRegime,h.threshold_small G] with t hb hd
      intro j
      have hv := (A.law t).target_pos
      have hr := hb.positive_rate
      exact ⟨by unfold a; positivity, fun _ ↦ contrastLoss_nonneg (half_pos b.lower) _ _ _,
        hb.contrast_moment (hd j) (G.range j).2 ((A.law t).thresholdAt_mem hb.dimension G j)⟩)
  obtain ⟨K,hk,hK⟩ := ht
  refine ⟨K,hk,((h.separation (half_pos he)).both hK).imp ?_⟩
  filter_upwards [h.bankRegime] with t hb
  rintro Y ⟨hq,h1⟩ j
  let M := A.law t
  have hs := M.contrast_control hb.outcomes (M.thresholdAt G j) Y (fun i ↦ (hq i).1)
  have hv := M.target_pos
  have hr := hb.rate_nonneg
  have ha : 0 ≤ K * a t j := by
    change 0 ≤ K * (M.V * (M.V ^ (G.η j / 2) + M.regretRate))
    positivity
  exact (le_of_sq_le_sq (hs.trans (h1 j)) ha).trans_eq (mul_left_comm _ _ _)

/-- Before comparison with the realized scale, the anchor error has an
arbitrarily small coefficient on the square root of the null probability. -/
theorem RegretRates.anchor_probability (h : RegretRates A l) (G : Grid g)
    (he : 0 < ε) (hb : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ EventBound (fun t ↦ (A.law t).P) l ε fun t Y ↦ ∀ j,
      let M := A.law t
      let δ := M.thresholdAt G j
      M.anchorError (1 / 8) δ Y ≤ β * (M.V * √(M.H δ 1 0)) + K * (M.V * M.regretRate) := by
  let := G.nonzero
  let a (t : T) (_ : Fin g) := (A.law t).V * (A.law t).regretRate
  let z (t : T) (j : Fin g) := (A.law t).V * √((A.law t).H ((A.law t).thresholdAt G j) 1 0)
  have hc : 0 < (Fintype.card (Fin g) : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨C,hC,ht⟩ := h.anchor_approximation G
    (show 0 < ε / Fintype.card (Fin g) * β ^ 2 by positivity)
  have hu := grid_moment_bound (μ := fun t ↦ (A.law t).P) (l := l) (a := a) (b := z)
    (X := fun t j ↦ (A.law t).anchorEnergy ((A.law t).thresholdAt G j))
    he hC hb.le (by
      filter_upwards [h.bankRegime,ht] with t hr hi
      intro j
      let M := A.law t
      have hv := (A.law t).target_pos
      refine ⟨mul_pos hv hr.positive_rate, mul_nonneg hv.le (sqrt_nonneg _), fun Y ↦ ?_,
        M.anchorEnergy_integrable hr.outcomes _, (hi j).trans_eq ?_⟩
      · exact mul_nonneg (by norm_num) (add_nonneg (blockLoss_nonneg _ _ _) (sq_nonneg _))
      · unfold z a
        rw [mul_pow, sq_sqrt ((A.law t).H_range _ _ _).1]
        ring)
  obtain ⟨K,hk,hK⟩ := hu
  refine ⟨K,hk,hK.imp ?_⟩
  filter_upwards [h.bankRegime] with t hr
  intro Y hy j
  have hv := (A.law t).target_pos
  have hp := hr.positive_rate
  exact le_of_sq_le_sq (((A.law t).anchorError_sq _ _).trans (hy j))
    (by positivity)

end TMO
