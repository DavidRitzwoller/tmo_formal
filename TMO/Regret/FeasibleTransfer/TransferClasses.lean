/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.TransferExpansion
public import TMO.Regret.Calibration.BankBounds
public import ELU.Algebra.FiniteSums.QuadPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Index classes in the conditional variance of the coupled change
-/

@[expose] public section
open ELU MeasureTheory ProbabilityTheory Filter Finset
namespace TMO
variable {b : Bounds} {n d s g : ℕ} (M : Model b n d s)
  {T : Type*} {A : ModelArray b T} {l : Filter T}

noncomputable def Model.changeMean (δ : ℝ) (i j k l : Fin n) : ℝ :=
  M.P[M.changeProduct δ i j k l]

theorem Model.changeMean_swap (δ : ℝ) (i j k l : Fin n) :
    M.changeMean δ i j k l = M.changeMean δ k l i j := by
  apply integral_congr_ae
  filter_upwards with Y
  unfold changeProduct primaryFourth changeCov
  rw [eventDifferenceCov_comm, mul_comm (primaryProduct i j Y)]

theorem Model.changeMean_right (δ : ℝ) (i j k l : Fin n) :
    M.changeMean δ i j k l = M.changeMean δ i j l k := by
  have hp (x : Fin n → ℝ) : M.fitEvent x δ k l = M.fitEvent x δ l k := by
    ext Y
    simp only [fitEvent, Set.mem_ofPred_eq, projectedScreen,
      mul_comm (mixRows (projection x) (M.populationOracle Y) _ k)]
  have hq : M.populationEvent δ k l = M.populationEvent δ l k := by
    ext Y
    simp only [populationEvent, Set.mem_ofPred_eq, oracleScreen,
      mul_comm (M.populationOracle Y _ k)]
  apply integral_congr_ae
  filter_upwards with Y
  simp only [changeProduct, changeCov, primaryFourth, primaryProduct, hp, hq,
    mul_comm (primary Y k) (primary Y l)]

theorem Model.changeMean_left (δ : ℝ) (i j k l : Fin n) :
    M.changeMean δ i j k l = M.changeMean δ j i k l := by
  rw [M.changeMean_swap, M.changeMean_right, M.changeMean_swap]

/-- Partition the full ordered sum. A repeated diagonal belongs to the
diagonal term. The equal-pair term contains both orders off the diagonal. -/
theorem Model.transfer_classes (δ : ℝ) :
    M.transferVariance δ =
      quadPart (fun i j k l ↦ i = j ∨ k = l) (M.changeMean δ) +
        quadPart sameOffPair (M.changeMean δ) + quadPart threeRows (M.changeMean δ) +
        quadPart fourDistinct (M.changeMean δ) := by
  rw [← quadPart_repeated, add_comm, quadPart_compl, M.transfer_expansion]
  simp only [quadAverage, changeMean, Fintype.card_fin]

/-- Conditional variance input to part (ii) of
`lem: fixed bank feasible oracle conditional moments`. -/
def ModelArray.TransferVarianceBounds (A : ModelArray b T) (l : Filter T) (G : Grid g) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in l, ∀ j r,
    let M := A.law t
    (M.withPrimary j).transferVariance (M.thresholdAt G r) ≤ C * (M.V * M.regretRate) ^ 2

theorem RegretRates.transfer_of_variance (h : RegretRates A l) (G : Grid g)
    (ht : A.TransferVarianceBounds l G) : A.TransferBounds l G := by
  obtain ⟨C,hc,hu⟩ := ht
  obtain ⟨K,hk,hK⟩ := b.transfer_mean
  refine ⟨K ^ 2 + C, by positivity, ?_⟩
  filter_upwards [h.bankRegime,(h.biasRates (η := 0) le_rfl).variance_regime zero_le_one,
    h.threshold_small G,hu] with t hb hv hd hm
  intro r j
  rw [(A.law t).ordered_error_sq, Model.transfer_second]
  refine (add_le_add (pow_le_pow_left₀ lpNorm_nonneg
    (hK (A.law t) hb hv j _ (hd r).1) 2) (hm j r)).trans_eq ?_
  ring

end TMO
