import TMO.ConsistentRegretMinimization
import Mathlib.Tactic.FinCases

open TMO ELU Filter
namespace RegretPair

-- A tie between the two penalized scores selects the larger index.
theorem choice {i : Fin 2} (f : Fin 2 → ℝ)
    (h : ∀ k, i = k ↔ (∀ j, f j ≤ f k) ∧ ∀ j, k < j → f j < f k) :
    i = if f 0 ≤ f 1 then 1 else 0 := by
  split
  · rename_i hf
    apply (h 1).mpr
    refine ⟨?_, fun j hj ↦ False.elim (by omega)⟩
    intro j
    fin_cases j
    · exact hf
    · exact le_rfl
  · rename_i hf
    have ht := lt_of_not_ge hf
    apply (h 0).mpr
    constructor
    · intro j
      fin_cases j
      · exact le_rfl
      · exact ht.le
    · intro j hj
      rw [show j = 1 by omega]
      exact ht

theorem minimum (f : Fin 2 → ℝ) {x : ℝ} (hm : IsLeast (Set.range f) x) :
    x = min (f 0) (f 1) := by
  refine le_antisymm (le_min (hm.2 (Set.mem_range_self 0)) (hm.2 (Set.mem_range_self 1))) ?_
  obtain ⟨i,rfl⟩ := hm.1
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

-- Expand both the chosen risk and its benchmark in Theorem 5.1.
example {b : Bounds} {T : Type*} {A : ModelArray b T} {l : Filter T}
    (h : RegretRates A l) (G : Grid 2) :
    IsBigOp (fun t ↦ (A.law t).P) l (fun t Y ↦
      let N := A.law t
      N.gridRisk G (if N.score G Y 0 ≤ N.score G Y 1 then 1 else 0) -
        min (N.gridRisk G 0) (N.gridRisk G 1))
      (fun t ↦ (A.law t).regretBound G) := by
  have hx := (consistent_regret_minimization h G).2
  have h1 (t : T) (Y : Data (A.n t) (A.d t)) := choice ((A.law t).score G Y)
    ((A.law t).selector_eq_iff G Y)
  have h2 (t : T) := minimum ((A.law t).gridRisk G) ((A.law t).minimum_gridRisk G)
  simp_rw [h1, h2] at hx
  exact hx

end RegretPair
