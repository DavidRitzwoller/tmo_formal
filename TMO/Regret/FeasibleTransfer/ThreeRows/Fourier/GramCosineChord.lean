/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.FeasibleTransfer.ThreeRows.Fourier.GramCosineTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximating a directional coefficient by a chord of covariance matrices
-/

@[expose] public section
open MeasureTheory Matrix Real Filter
open scoped Topology
open ELU
namespace TMO

variable {B S : Matrix (Fin 4) (Fin 4) ℝ} {d : ℕ} {w : Fin d → ℝ} {t c C : ℝ}

theorem InCovBall.chord {I : Type*} {B S : Matrix I I ℝ}
    (hs : InCovBall B 1 S) (hb : B.PosSemidef) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    InCovBall B t (B + t • (S - B)) := by
  refine ⟨((inCovBall_self hb zero_le_one).segment hs ⟨ht,ht'⟩).1, fun i j ↦ ?_⟩
  rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, abs_mul, abs_of_nonneg ht]
  exact mul_le_of_le_one_right ht (hs.2 i j)

theorem gramCosine_chord (hb : GramReference B) (hd : 128 ≤ d)
    (hc : 0 < c) (hC : 0 < C) (hw : ∀ j, c ≤ w j) (hw' : ∀ j, |w j| ≤ C)
    (hs : InCovBall B 1 S) (ht : 0 < t) (ht' : t ≤ 1 / 16) (u v : ℝ) :
    |(gramCosine w B u v - gramCosine w (B + t • (S - B)) u v) / t -
      gramCosineSlope w B u v (B - S)| ≤
      gramPairConstant c C * d * t * (1 + u ^ 2)⁻¹ * (1 + v ^ 2)⁻¹ := by
  have hp := TMO.InCovBall.chord hs hb.psd ht.le (by linarith)
  have he (i j) := (abs_sub_comm (B i j) _).trans_le (hp.2 i j)
  have H := gramCosine_taylor hb hd hc hC hw hw' ht.le ht' hp
    (inCovBall_self hb.psd ht.le) ht.le he u v
  rw [show B - (B + t • (S - B)) = t • (B - S) by
    rw [← neg_sub S B, smul_neg]; abel, map_smul, smul_eq_mul] at H
  rw [div_sub' ht.ne', abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact H.trans_eq (by ring)

theorem measurable_gramCosineSlope (hb : GramReference B) (hd : 128 ≤ d)
    (hc : 0 < c) (hC : 0 < C) (hw : ∀ j, c ≤ w j) (hw' : ∀ j, |w j| ≤ C)
    (hs : InCovBall B 1 S) :
    Measurable (Function.uncurry (fun u v ↦ gramCosineSlope w B u v (B - S))) := by
  let t := fun n : ℕ ↦ 1 / ((n : ℝ) + 16)
  have ht (n) : 0 < t n := by unfold t; positivity
  have hu (n) : t n ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left (by positivity))
  have hl : Tendsto t atTop (𝓝 0) := by
    simp only [t, one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ))
      (fun _ ↦ le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop)
  let F := fun n (z : ℝ × ℝ) ↦ (gramCosine w B z.1 z.2 -
    gramCosine w (B + t n • (S - B)) z.1 z.2) / t n
  refine measurable_of_tendsto_metrizable (f := F) (fun n ↦ ?_) (tendsto_pi_nhds.mpr ?_)
  · have hp := TMO.InCovBall.chord hs hb.psd (ht n).le (show t n ≤ 1 by linarith [hu n])
    exact ((measurable_gramCosine hb.psd w).sub (measurable_gramCosine hp.1 w)).div_const _
  intro z
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le
      (h := fun n ↦ gramPairConstant c C * d * t n * (1 + z.1 ^ 2)⁻¹ * (1 + z.2 ^ 2)⁻¹)
      tendsto_const_nhds ?_
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_))
  · simpa only [mul_zero, zero_mul] using
      (((hl.const_mul (gramPairConstant c C * d)).mul_const ((1 + z.1 ^ 2)⁻¹)).mul_const
        ((1 + z.2 ^ 2)⁻¹))
  · rw [Real.norm_eq_abs]
    exact gramCosine_chord hb hd hc hC hw hw' hs (ht n) (hu n) _ _

noncomputable def gramChordConstant (c C : ℝ) :=
  32 * gramFrequencyScale c ^ 2 + gramPairConstant c C

theorem gramChordConstant_nonneg (c C : ℝ) : 0 ≤ gramChordConstant c C :=
  add_nonneg (by positivity) (gramPairConstant_nonneg _ _)

theorem gramCosineSlope_bound (hb : GramReference B) (hd : 128 ≤ d)
    (hc : 0 < c) (hC : 0 < C) (hw : ∀ j, c ≤ w j) (hw' : ∀ j, |w j| ≤ C)
    (hs : InCovBall B 1 S) (u v : ℝ) :
    |gramCosineSlope w B u v (B - S)| ≤
      gramChordConstant c C * d * (1 + u ^ 2)⁻¹ * (1 + v ^ 2)⁻¹ := by
  have ht : (0 : ℝ) < 1 / 16 := by norm_num
  have h := gramCosine_chord hb hd hc hC hw hw' hs ht le_rfl u v
  have h0 := gramCosine_decay hb hd hc hw le_rfl (inCovBall_self hb.psd ht.le) u v
  have h1 := gramCosine_decay hb hd hc hw le_rfl
    (TMO.InCovBall.chord hs hb.psd ht.le (by norm_num)) u v
  have hp : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hg := gramPairConstant_nonneg c C
  have hq := div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h0 h1)) ht.le
  rw [← abs_of_pos ht, ← abs_div, abs_of_pos ht] at hq
  refine le_trans ?_ (le_trans (add_le_add h hq) ?_)
  · rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
  unfold gramChordConstant
  rw [show gramPairConstant c C * d * (1 / 16) * (1 + u ^ 2)⁻¹ * (1 + v ^ 2)⁻¹ +
      (gramFrequencyScale c ^ 2 * (1 + u ^ 2)⁻¹ * (1 + v ^ 2)⁻¹ +
       gramFrequencyScale c ^ 2 * (1 + u ^ 2)⁻¹ * (1 + v ^ 2)⁻¹) / (1 / 16) =
    (32 * gramFrequencyScale c ^ 2 + gramPairConstant c C * d * (1 / 16)) *
      (1 + u ^ 2)⁻¹ * (1 + v ^ 2)⁻¹ by ring, add_mul _ _ (d : ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add
    (le_mul_of_one_le_right (by positivity) hp)
    (mul_le_of_le_one_right (by positivity) (by norm_num))) (by positivity)) (by positivity)

end TMO
