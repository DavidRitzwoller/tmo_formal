import TMO.Regret.FeasibleTransfer.SharedGramTransfer

open TMO
open ELU Matrix Real MeasureTheory

-- Observe three dependent rows, with independent columns.
-- Both transformed products use exactly the same array as the originals.
example {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {μ : Measure Ω}
    {d : ℕ} (hd : 128 ≤ d) {A P : Matrix I I ℝ} {B : Matrix (Fin d) (Fin d) ℝ}
    {X : Ω → Fin d → I → ℝ} (h : GaussianArray μ X A B) (ha : A.PosSemidef) (hb : B.PosDef)
    (hw : ∀ j, 1 ≤ hb.1.eigenvalues j) (hw' : ∀ j, |hb.1.eigenvalues j| ≤ 2)
    (i j k : I) (δ : ℝ) {r F : ℝ} (hr : 0 ≤ r) (hf : 0 ≤ F)
    (h0 : ∀ u v : Fin 4, A (![i,j,i,k] u) (![i,j,i,k] v) = sharedReference u v)
    (hg : GramRemoval A P ![i,j,i,k] r) :
    let a := fun u ↦ {ω | δ ≤ |rowGram (mixRows P (X ω)) i u / d|}
    let b := fun u ↦ {ω | δ ≤ |rowGram (X ω) i u / d|}
    let x := eventDifferenceCov μ (a j) (b j) (a k) (b k)
    |x| ≤ F * r → ∃ χ : ℝ, |χ| ≤ sharedCost 1 2 d δ ∧
      |x - removalCov A P i i * χ| ≤ 96 * (F + sharedCost 1 2 d δ) * r ^ 2 := by
  intro a b x hx
  have he : x = gramDifference hb.1.eigenvalues δ A P ![i,j,i,k] :=
    TMO.GaussianArray.gramEndpoint_difference h ha hb P ![i,j,i,k] δ
  rw [he] at hx ⊢
  obtain ⟨χ,hχ,ht⟩ := sharedGram_transfer I hd one_pos (by norm_num : (0 : ℝ) < 2) hw hw' δ
  refine ⟨χ,hχ,?_⟩
  simpa using ht ha (le_refl 0) (fun u v ↦ by simp [h0 u v]) hr hg hf hx
