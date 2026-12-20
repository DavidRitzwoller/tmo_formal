/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import TMO.AuxiliaryScales
public import ELU.Probability.WeightedGramModerate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Conditional screening law

Fix the centered primary vector in each row. Independence of the oracle
array permits calculation on its original probability space. The primary
vectors and ordered pairs can vary freely along the limiting filter.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Real Filter
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} {T : Type*}

/-- Display `eq: exact screening pair parameters`. -/
noncomputable def ψ (Ξ : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) : ℝ :=
  √(Ξ i i * Ξ k k)

/-- Real division gives the manuscript's value zero at zero scale. -/
noncomputable def ρ (Ξ : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) : ℝ :=
  Ξ i k / ψ Ξ i k

/-- One primary vector and ordered pair per model. Arbitrary filters can
encode all such vectors and pairs on each good event. -/
structure ScreeningRows (A : ModelArray b T) where
  x : (t : T) → Fin (A.n t) → ℝ
  i : (t : T) → Fin (A.n t)
  k : (t : T) → Fin (A.n t)

variable {A : ModelArray b T} {l : Filter T} (R : ScreeningRows A)

/-- Pair scale after projection. -/
noncomputable def ScreeningRows.spread (t : T) : ℝ :=
  ψ ((A.law t).projectedCov (R.x t)) (R.i t) (R.k t)

/-- Pair correlation after projection. -/
noncomputable def ScreeningRows.corr (t : T) : ℝ :=
  ρ ((A.law t).projectedCov (R.x t)) (R.i t) (R.k t)

/-- Conditional screening variable at the given primary vector. -/
noncomputable def ScreeningRows.stat (t : T) (Y : Data (A.n t) (A.d t)) : ℝ :=
  projectedScreen (R.x t) ((A.law t).oracle Y) (R.i t) (R.k t)

/-- The centering term in `eq: null moderate deviation standardization`. -/
noncomputable def ScreeningRows.shift (t : T) : ℝ :=
  gramCenter (A.law t).θ (R.spread t) (R.corr t)

/-- The scale in `eq: null moderate deviation standardization`. -/
noncomputable def ScreeningRows.scale (t : T) : ℝ :=
  gramScale (A.law t).θ (R.spread t) (R.corr t)

/-- Positive pair scale on the probability-one set of valid residual vectors. -/
theorem ScreeningRows.spread_pos (t : T) (hx : GoodPrimary (R.x t)) : 0 < R.spread t :=
  Real.sqrt_pos.mpr (mul_pos ((A.law t).projected_diag_pos hx _)
    ((A.law t).projected_diag_pos hx _))

/-- Positive conditional standard deviation when there is an auxiliary outcome. -/
theorem ScreeningRows.scale_pos (t : T) (hx : GoodPrimary (R.x t)) (hd : 0 < A.d t) :
    0 < R.scale t :=
  gramScale_pos (R.spread_pos t hx) ((A.law t).θ_sq_pos hd) _

/-- The two signed moderate deviation estimates after conditional
standardization. The event and the threshold may vary with the model. -/
theorem ScreeningRows.moderate (h : Growth A l) (hx : ∀ᶠ t in l, GoodPrimary (R.x t))
    {u : T → ℝ} (hu : Tendsto u l atTop)
    (hud : Tendsto (fun t ↦ u t / √(A.d t : ℝ)) l (𝓝 0)) :
    ModerateTails l (fun t ↦ (A.law t).P)
      (fun t Y ↦ (R.stat t Y - R.shift t) / R.scale t) u := by
  choose G hg hi he using fun t ↦ (A.law t).projected_representation (R.x t)
  refine moderateTails_gram (G := G) (A := fun t ↦ (A.law t).projectedCov (R.x t))
    (i := R.i) (k := R.k) (w := fun t ↦ (A.law t).θ) (ψ := R.spread) (ρ := R.corr)
    (K := b.C / b.c) hg (fun t Y ↦ he t Y (R.i t) (R.k t)) hu hud ?_
  filter_upwards [hx, h.outcomes.eventually (eventually_gt_atTop 0)] with t ht hd
  have hp := (A.law t).projected_diag_pos ht
  exact ⟨hp _, hp _, Real.sqrt_mul (hp _).le _, rfl, (A.law t).θ_sq_pos hd,
    (A.law t).θ_normalized⟩

end TMO
