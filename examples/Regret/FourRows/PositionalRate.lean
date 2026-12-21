import TMO.Regret.FeasibleTransfer.FourRows.Sums.PositionalRate

open TMO
open ELU MeasureTheory

-- Each summand is integrable as a whole. The positional functions themselves
-- may be arbitrary. Centering annihilates the unrestricted average.
example {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}
    (v : Ω → I → ℝ) (u : Ω → Fin 2 × Fin 2 → I → I → ℝ)
    (hv : ∀ᵐ x ∂μ, ∑ i, v x i = 0)
    (hi : ∀ i j k l, Integrable
      (fun x ↦ rowFourth v i j k l x * positionalSum (u x) i j k l) μ) :
    quadAverage (fun i j k l ↦ ∫ x, rowFourth v i j k l x * positionalSum (u x) i j k l ∂μ) =
      0 := by
  apply quadAverage_integral_zero hi
  filter_upwards [hv] with x hx
  exact quadAverage_positional hx (u x)
