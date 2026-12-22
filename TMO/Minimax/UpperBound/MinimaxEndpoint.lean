/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Minimax.MinimaxRates
public import TMO.Reparametrization
public import ELU.Asymptotics.Rates.LogInverseComparison
public import ELU.Asymptotics.ModerateDeviations.ConditionalLogRate
import Mathlib.Tactic.Linarith

/-!
# Uniform endpoint conditions in Theorem 4.2(ii)

The two extra limits imply the hypotheses of Lemma 4.1(ii) under
the limiting filter on all admissible laws at each dimension.
-/

@[expose] public section
open Filter Real Topology ELU
namespace TMO

universe u

variable {b : Bounds} {T : Type u} {A : ModelArray b T} {l : Filter T}

theorem MinimaxEndpointRates.endpointRates
    (h : MinimaxEndpointRates A.n A.d A.s l) : EndpointRates A l := by
  have hg : Growth A l := ⟨h.units, h.outcomes⟩
  have hs : Tendsto (fun i ↦ (A.s i : ℝ) / A.n i) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h.sparse
    filter_upwards [h.outcomes.eventually (eventually_ge_atTop 1)] with i hi
    have hd : 1 ≤ √(A.d i) := Real.one_le_sqrt.mpr (by exact_mod_cast hi)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hd) (by positivity)
  have hn : Tendsto (fun i ↦ (A.n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h.units
  refine ⟨hg,hs,?_,?_⟩
  · refine tendsto_sq_log_inv_of_le (Eventually.of_forall fun i ↦ (A.law i).target_pos)
      ?_ hs (Eventually.of_forall fun _ ↦ by positivity) ?_
    · have hS : Tendsto (fun i ↦ (A.s i : ℝ)) l atTop :=
        tendsto_natCast_atTop_atTop.comp h.layers
      filter_upwards [hS.eventually (eventually_ge_atTop b.C)] with i hi
      exact (A.law i).target_bounds.2.trans (div_le_div_of_nonneg_right hi (by positivity))
    · simpa only [inv_div] using h.projection
  · have hr := h.moderate.const_mul 2
    rw [mul_zero] at hr
    refine squeeze_zero' ?_ ?_ hr
    · filter_upwards [hg.log_target.eventually (eventually_ge_atTop 0)] with i hi
      exact div_nonneg hi (by positivity)
    · filter_upwards [hn.eventually (eventually_ge_atTop b.c⁻¹)] with i hi
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (log_inv_le_two_log b.lower hi (A.law i).target_bounds.1) (by positivity)

variable {n d s : T → ℕ}

/-- Transfer an assertion valid along any admissible law array to
all laws at once. The pullback filter retains all variation in laws. -/
theorem MinimaxEndpointRates.uniform (h : MinimaxEndpointRates n d s l)
    {p : ∀ {u v w : ℕ}, Model b u v w → Prop}
    (hp : ∀ {I : Type u} {D : ModelArray b I} {f : Filter I},
      MinimaxEndpointRates D.n D.d D.s f → ∀ᶠ i in f, p (D.law i)) :
    ∀ᶠ i in l, ∀ M : Model b (n i) (d i) (s i), p M := by
  let Z := Σ i, Model b (n i) (d i) (s i)
  let F : Filter Z := l.comap Sigma.fst
  let D : ModelArray b Z := ⟨n ∘ Sigma.fst, d ∘ Sigma.fst, s ∘ Sigma.fst, Sigma.snd⟩
  have hf : Tendsto (fun z : Z ↦ z.1) F l := tendsto_comap
  have hr : MinimaxEndpointRates D.n D.d D.s F :=
    ⟨⟨h.units.comp hf, h.outcomes.comp hf, h.layers.comp hf, h.sparse.comp hf⟩,
      h.projection.comp hf, h.moderate.comp hf⟩
  exact eventually_all_rows.mp (hp (D := D) hr)

end TMO
