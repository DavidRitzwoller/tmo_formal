/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Reparametrization.ProjectionStability.ProjectionEvent

/-!
# Uniformity over null pairs and primary vectors

The projection stability estimate controls an exceptional probability
before the secondary outcomes enter the screening statistic.
-/

@[expose] public section
open MeasureTheory Filter Real
open scoped Topology
namespace TMO

variable {b : Bounds} {n d s : ℕ} {T S : Type*} {A : ModelArray b T} {l : Filter T}

/-- Probability of the complement under the primary residual law. -/
noncomputable def Model.projectionFailure (M : Model b n d s) (K : ℝ) (i k : Fin n) : ℝ :=
  (M.P.map primary).real (M.projectionEvent K i k)ᶜ

/-- Display `eq: null pair projection stability`, expressed with a single
constant for every null pair and each fixed power. -/
def ModelArray.ProjectionStability (A : ModelArray b T) (l : Filter T) : Prop :=
  ∀ q : ℝ, 0 < q → ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l,
    ∀ p : (A.law t).NullPair,
      (A.law t).projectionFailure K p.val.1 p.val.2 ≤ ε * (A.law t).V ^ q

/-- Pull back the model array to the set of rows with extra indices. -/
def ModelArray.reindex (A : ModelArray b T) (f : S → T) : ModelArray b S where
  n r := A.n (f r)
  d r := A.d (f r)
  s r := A.s (f r)
  law r := A.law (f r)

/-- Reindexing along a convergent map preserves all three rates. -/
theorem EndpointRates.reindex (h : EndpointRates A l) {f : S → T} {g : Filter S}
    (hf : Tendsto f g l) : EndpointRates (A.reindex f) g :=
  ⟨⟨h.units.comp hf, h.outcomes.comp hf⟩, h.sparse.comp hf, h.projection.comp hf,
    h.moderate.comp hf⟩

end TMO
