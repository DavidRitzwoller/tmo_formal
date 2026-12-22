/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.TransferContrast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probability and standard deviation consequences of the transfer moment
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Filter Real
namespace TMO
variable {b : Bounds} {n d s g : ℕ} {M : Model b n d s} {δ B ε : ℝ}
  {T : Type*} {A : ModelArray b T} {l : Filter T}

theorem RegretRates.transfer_probability (h : RegretRates A l) (G : Grid g) (he : 0 < ε)
    (hb : 0 ≤ B) (ht : ∀ᶠ t in l, ∀ j, (A.law t).TransferMoment ((A.law t).thresholdAt G j) B) :
    ∃ K : ℝ, 0 < K ∧ EventBound (fun t ↦ (A.law t).P) l ε fun t Y ↦ ∀ j,
      let M := A.law t
      M.transferError (M.thresholdAt G j) Y ≤ M.V * (K * M.regretRate) := by
  let := G.nonzero
  let a (t : T) (_ : Fin g) := (A.law t).V * (A.law t).regretRate
  have hc := b.lower
  obtain ⟨K,hk,hK⟩ := grid_square_bound (μ := fun t ↦ (A.law t).P) (l := l) (a := a)
    (X := fun t j ↦ (A.law t).transferEnergy ((A.law t).thresholdAt G j)) (half_pos he)
    (show 0 ≤ (2 + 8 / (b.c / 2)) * B by positivity) (by
      filter_upwards [h.bankRegime,ht] with t hr hu
      intro j
      exact ⟨mul_pos (A.law t).target_pos hr.positive_rate,
        fun _ ↦ contrastLoss_nonneg (half_pos hc) _ _ _, (hu j).energy hr.outcomes⟩)
  refine ⟨K,hk,((h.separation (half_pos he)).both hK).imp ?_⟩
  filter_upwards [h.bankRegime] with t hr
  rintro Y ⟨hq,h1⟩ j
  have hs := (A.law t).transfer_control hr.outcomes ((A.law t).thresholdAt G j) Y
    (fun i ↦ (hq i).1)
  have ha : 0 ≤ K * a t j := mul_nonneg hk.le
    (mul_nonneg (A.law t).target_pos.le hr.rate_nonneg)
  exact (le_of_sq_le_sq (hs.trans (h1 j)) ha).trans_eq (mul_left_comm _ _ _)

theorem BankRegime.population_deviation (h : BankRegime M)
    (hd : δ ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    √(Var[M.populationEstimate δ; M.P]) ≤
      √b.bankVarianceFactor * (M.V * √(M.H δ 1 0) + M.V * M.regretRate) := by
  have hx := h.member_variance hd 0
  rw [M.bankEstimate_zero] at hx
  refine (sqrt_le_sqrt hx).trans ?_
  rw [mul_assoc, sqrt_mul b.bankVarianceFactor_nonneg, sqrt_mul (sq_nonneg _),
    sqrt_sq M.target_pos.le, ← mul_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ M.target_pos.le) (sqrt_nonneg _)
  apply Real.sqrt_le_iff.mpr
  exact ⟨add_nonneg (sqrt_nonneg _) h.rate_nonneg, by
    nlinarith only [sq_sqrt (M.H_range δ 1 0).1,
      mul_nonneg (sqrt_nonneg (M.H δ 1 0)) h.rate_nonneg]⟩

noncomputable def Bounds.deviationFactor (b : Bounds) (B K : ℝ) : ℝ :=
  √b.bankVarianceFactor * (b.scaleFactor + K + 1) + √B

theorem Bounds.deviationFactor_nonneg (b : Bounds) (B : ℝ) {K : ℝ} (hk : 0 ≤ K) :
    0 ≤ b.deviationFactor B K := by
  have := b.scaleFactor_pos
  unfold deviationFactor
  positivity

theorem BankRegime.transfer_deviation (h : BankRegime M)
    (hd : δ ∈ Set.Icc (0 : ℝ) (1 / 4)) (hb : 0 ≤ B) (ht : M.TransferMoment δ B)
    (Y : Data n d) {K : ℝ} (hk : 0 ≤ K)
    (hs : M.V * √(M.H δ 1 0) ≤ b.scaleFactor * M.bankScale δ Y + K * (M.V * M.regretRate)) :
    √(Var[fun z ↦ estimate z 0 δ; M.P]) ≤
      b.deviationFactor B K * (M.bankScale δ Y + M.V * M.regretRate) := by
  have hv := mul_nonneg M.target_pos.le h.rate_nonneg
  have hS := M.bankScale_nonneg δ Y
  have hf := b.scaleFactor_pos
  refine (ht.deviation hb h.rate_nonneg).trans ((add_le_add
    ((h.population_deviation hd).trans (mul_le_mul_of_nonneg_left
      (add_le_add hs le_rfl) (sqrt_nonneg _))) le_rfl).trans ?_)
  unfold Bounds.deviationFactor
  have h1 : 0 ≤ √b.bankVarianceFactor * (K + 1) * M.bankScale δ Y := by positivity
  have h2 : 0 ≤ √b.bankVarianceFactor * b.scaleFactor * (M.V * M.regretRate) := by positivity
  linarith only [h1,h2,mul_nonneg (sqrt_nonneg B) hS]

end TMO
