/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.GramPairTrace
public import ELU.Probability.Gaussian.CharacteristicFunctions.ArrayTransformTaylor
public import ELU.Probability.Gaussian.CharacteristicFunctions.ArrayTransformDecay
public import ELU.Probability.Gaussian.CharacteristicFunctions.QuadraticArrayLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fourier coefficients for two weighted Gram entries
-/

@[expose] public section
open Matrix Real Finset
open ELU
namespace TMO

variable {d : ℕ} {w : Fin d → ℝ} {c C : ℝ} {S : Matrix (Fin 4) (Fin 4) ℝ}

/-- The entries in the exponent are sums divided by the square root
of the number of columns. Both frequencies are real and signed. -/
noncomputable def gramPairSymbol (w : Fin d → ℝ) (u v : ℝ) (j : Fin d) :=
  gramPairMatrix (w j * u / (2 * √d)) (w j * v / (2 * √d))

noncomputable def gramFrequency (C u v : ℝ) := C * (|u| + |v|)

noncomputable def gramDenominator (c u v : ℝ) := 1 + c ^ 2 * (u ^ 2 + v ^ 2) / 128

theorem gramDenominator_one (c u v : ℝ) : 1 ≤ gramDenominator c u v :=
  le_add_of_nonneg_right (by positivity)

theorem gramPairSymbol_lower (hd : 0 < d) (hs : GramPairGeometry S)
    (hc : 0 < c) (hw : ∀ j, c ≤ w j) (u v : ℝ) (j : Fin d) :
    let A := gramPairSymbol w u v j
    128 * (c ^ 2 * (u ^ 2 + v ^ 2) / 128) ≤ 4 * d * (S * A * S * A).trace := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  dsimp only [gramPairSymbol]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs.lower _ _) (by positivity))
  have h := pow_le_pow_left₀ hc.le (hw j) 2
  simp only [div_pow, mul_pow, sq_sqrt hd'.le]
  calc
    _ = c ^ 2 * (u ^ 2 + v ^ 2) := by ring
    _ ≤ w j ^ 2 * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by field_simp; ring

theorem gramPairSymbol_decay (hd : 128 ≤ d) (hs : GramPairGeometry S) (hp : S.PosSemidef)
    (hc : 0 < c) (hw : ∀ j, c ≤ w j) (u v : ℝ) :
    ‖arrayPhi (gramPairSymbol w u v) S‖ ≤ 1 / gramDenominator c u v ^ 16 :=
  arrayPhi_decay hd (by positivity : 0 ≤ c ^ 2 * (u ^ 2 + v ^ 2) / 128) hp
    (fun j ↦ gramPairMatrix_hermitian _ _) (gramPairSymbol_lower (by omega) hs hc hw u v)

theorem gramPairSymbol_bound (hd : 0 < d) (hC : 0 < C) (hw : ∀ j, |w j| ≤ C) (u v : ℝ)
    (j : Fin d) (a b : Fin 4) : |gramPairSymbol w u v j a b| ≤ gramFrequency C u v / √d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he (x : ℝ) (hx : |x| ≤ |u| + |v|) :
      |w j * x / (2 * √d)| ≤ gramFrequency C u v / √d := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * √d)]
    refine (div_le_div_of_nonneg_right (mul_le_mul (hw j) hx (abs_nonneg _) hC.le)
      (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [sqrt_nonneg (d : ℝ)])
  exact gramPairMatrix_bound (he u (le_add_of_nonneg_right (abs_nonneg _)))
    (he v (le_add_of_nonneg_left (abs_nonneg _))) a b

end TMO
