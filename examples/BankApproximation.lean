import TMO.Regret.OracleBank.BankApproximation

open TMO MeasureTheory ELU Real Filter
namespace BankApproximationExample

-- Exact conditional mean identification and a quantitative bound
-- for the corresponding error in units of the target variance.
example {b : Bounds} {n d s : ℕ} {M : Model b n d s} (h : BankRegime M) (δ : ℝ) :
    (∫ Y, ((M.bankTrace δ Y - M.bankMean δ) / M.V) ^ 2 ∂M.P) ≤
      8 * (3 * b.C + 1) ^ 2 * M.regretRate ^ 2 := by
  have hv := M.target_pos
  simp_rw [div_pow]
  rw [integral_div]
  exact (div_le_iff₀ (by positivity)).mpr ((h.bankTrace_error δ).trans_eq (by ring))

-- The chosen tolerance works simultaneously on an arbitrary fixed grid.
example {b : Bounds} {g : ℕ} {T : Type*} {A : ModelArray b T} {l : Filter T}
    (h : RegretRates A l) (G : Grid g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l, ∀ k, let M := A.law i
      let δ := M.thresholdAt G k
      (∫ Y, M.anchorEnergy δ Y ∂M.P) ≤ M.V ^ 2 *
        ((3 * exp 1 / 100) * M.V ^ G.η k + K * M.regretRate ^ 2) := by
  obtain ⟨K,hk,ht⟩ := h.anchor_approximation G (ε := 1 / 100) (by norm_num)
  refine ⟨K,hk,?_⟩
  filter_upwards [h.bankRegime, ht] with i hb he
  intro k
  have hr := (A.law i).rare_probability hb.toCorrectionRegime (G.range k).2
    ((A.law i).thresholdAt_mem hb.dimension G k)
  exact (he k).trans (mul_le_mul_of_nonneg_left (add_le_add
    ((mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 1 / 100)).trans_eq (by ring))
    le_rfl) (sq_nonneg _))

end BankApproximationExample
