/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Model.Asymptotics
public import TMO.Reparametrization.ScreeningContinuity
import Mathlib.Tactic.Positivity

/-!
# The threshold grid and the rate in Theorem 5.1

The grid is fixed as the law and both dimensions vary. Its indices
are numbered from zero in Lean. The objective values use the true
endpoints of the feasible screening rule.
-/

@[expose] public section
open MeasureTheory Filter Real
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s g : ℕ} (M : Model b n d s) {T : Type*}

/-- The fixed ordered grid from Section 5. -/
structure Grid (g : ℕ) where
  size : 2 ≤ g
  η : Fin g → ℝ
  ordered : StrictMono η
  range : ∀ k, η k ∈ Set.Ioc 0 1

theorem Grid.nonzero (G : Grid g) : NeZero g := ⟨by have := G.size; omega⟩

/-- Assumption `assu: nonpositive`, with ties included at every cutoff. -/
def Model.NonPositive : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    (∑ i, ∑ k, if t ≤ |M.units.mat i k| then M.units.mat i k else 0) /
      (n : ℝ) ^ 2 ∈ Set.Icc 0 M.V

noncomputable def Model.thresholdAt (G : Grid g) (k : Fin g) : ℝ :=
  M.endpoint (G.η k)

/-- The signed objective in `eq: true bias and optimizer`. -/
noncomputable def Model.gridBias (G : Grid g) (k : Fin g) : ℝ :=
  M.bias (M.thresholdAt G k)

noncomputable def Model.gridRisk (G : Grid g) (k : Fin g) : ℝ :=
  M.risk (M.thresholdAt G k)

theorem Model.thresholdAt_mem (hd : 2 ≤ d) (G : Grid g) (k : Fin g) :
    M.thresholdAt G k ∈ M.thresholds (G.η k) := by
  rw [(M.reparametrization_ray M.three_le hd (G.range k).1.le).2]
  exact Set.mem_Ici.mpr le_rfl

/-- All three summands of `eq: regret rate condition`. -/
noncomputable def Model.regretRate : ℝ :=
  √(d * M.V) * log M.V⁻¹ ^ ((3 : ℝ) / 2) + log M.V⁻¹ / √d + √(s * √d / n)

/-- The additional assumptions of Theorem 5.1. -/
structure RegretRates (A : ModelArray b T) (l : Filter T) : Prop extends Growth A l where
  nonpositive : ∀ t, (A.law t).NonPositive
  rate : Tendsto (fun t ↦ (A.law t).regretRate) l (𝓝 0)

end TMO
