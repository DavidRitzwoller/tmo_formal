/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.GramSquareEvent
public import ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramPerturbation
public import ELU.Analysis.Inequalities.ParameterPerturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marginals in a mixed change of two Gram covariances
-/

@[expose] public section
open Matrix Real
open ELU
namespace TMO

variable {B S T U V : Matrix (Fin 4) (Fin 4) ℝ} {d : ℕ} {r e z : ℝ}

/-- The first pair depends only on the first choice and the second only on the second. -/
structure GramMargins (T S U V : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  left₁ : ∀ i j, i < 2 → j < 2 → T i j = S i j
  left₀ : ∀ i j, i < 2 → j < 2 → U i j = V i j
  right₁ : ∀ i j, 2 ≤ i → 2 ≤ j → T i j = U i j
  right₀ : ∀ i j, 2 ≤ i → 2 ≤ j → S i j = V i j

theorem GramMargins.mixed (h : GramMargins T S U V) (ht : T.IsHermitian)
    (hs : S.IsHermitian) (hu : U.IsHermitian) (hv : V.IsHermitian)
    (hz : T 0 2 - S 0 2 - (U 0 2 - V 0 2) = z) :
    SharedMixed (T - S - (U - V)) z := by
  refine ⟨fun i ↦ ?_, hz, ?_⟩
  · rcases lt_or_ge i 2 with hi | hi
    · simp [h.left₁ i i hi hi, h.left₀ i i hi hi]
    · simp [h.right₁ i i hi hi, h.right₀ i i hi hi]
  · simpa only [Matrix.sub_apply, ← ht.apply 0 2, ← hs.apply 0 2,
      ← hu.apply 0 2, ← hv.apply 0 2, star_trivial] using hz

theorem gramMargin_change (hd : 1 ≤ d) (w : Fin d → ℝ) (δ : ℝ)
    (hb : GramReference B) {i j : Fin 4} (hij : B i j = 0)
    (hr : r ≤ 1 / 16) (ht : InCovBall B r T) (hs : InCovBall B r S)
    (he : e ≤ 1 / 4) (hh : ∀ k l, |T k l - S k l| ≤ e) :
    |gramMargin w δ T i j - gramMargin w δ S i j| ≤ 1152 * e * √d := by
  have hD {M} (h : InCovBall B r M) (k) : |M k k - 1| ≤ r := by
    simpa only [hb.diag] using h.2 k k
  have hC {M} (h : InCovBall B r M) : |M i j| ≤ r := by
    simpa only [hij, sub_zero] using h.2 i j
  have hL {M} (h : InCovBall B r M) : 1 / 2 ≤ √(M i i * M j j) - |M i j| := by
    have hg := geometric_mean_close (by linarith : r ≤ 1 / 2) (hD h i) (hD h j)
    linarith only [hr, hC h, (abs_le.mp hg).1]
  have hp : |S i j / √(S i i * S j j)| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (sqrt_nonneg _), div_le_iff₀ (by
      linarith only [hL hs, abs_nonneg (S i j)] : 0 < √(S i i * S j j))]
    linarith only [hL hs]
  have hx := scale_correlation_change (by linarith : r ≤ 1 / 4) he (hD hs i)
    (hD hs j) (hh i i) (hh j j) hp (hh i j)
  exact (gaussianGramTail_change w δ hd (by norm_num : (0 : ℝ) < 1 / 2)
    (hL hs) (hL ht) (R := 18 * e)
    (by linarith only [hx, hh i j, abs_nonneg (T i j / √(T i i * T j j) -
      S i j / √(S i i * S j j))])).trans_eq (by ring)

theorem GramMargins.identity (h : GramMargins T S U V) (hd : 0 < d) (w : Fin d → ℝ) (δ : ℝ)
    (ht : T.PosSemidef) (hs : S.PosSemidef) (hu : U.PosSemidef) (hv : V.PosSemidef) :
    weightedGramCov w δ T 0 1 2 3 - weightedGramCov w δ S 0 1 2 3 -
      (weightedGramCov w δ U 0 1 2 3 - weightedGramCov w δ V 0 1 2 3) =
    gramSquare w (δ * √d) T - gramSquare w (δ * √d) S -
      (gramSquare w (δ * √d) U - gramSquare w (δ * √d) V) -
      (gramMargin w δ T 0 1 - gramMargin w δ U 0 1) *
      (gramMargin w δ T 2 3 - gramMargin w δ S 2 3) := by
  rw [weightedGramCov_square hd ht, weightedGramCov_square hd hs, weightedGramCov_square hd hu,
    weightedGramCov_square hd hv]
  unfold gramMargin
  have h0 : (0 : Fin 4) < 2 := by decide
  have h1 : (1 : Fin 4) < 2 := by decide
  have h2 : (2 : Fin 4) ≤ 2 := le_rfl
  have h3 : (2 : Fin 4) ≤ 3 := by decide
  simp only [h.left₁ _ _ h0 h0, h.left₁ _ _ h1 h1, h.left₁ _ _ h0 h1,
    h.left₀ _ _ h0 h0, h.left₀ _ _ h1 h1, h.left₀ _ _ h0 h1,
    h.right₁ _ _ h2 h2, h.right₁ _ _ h3 h3, h.right₁ _ _ h2 h3,
    h.right₀ _ _ h2 h2, h.right₀ _ _ h3 h3, h.right₀ _ _ h2 h3]
  ring

end TMO
