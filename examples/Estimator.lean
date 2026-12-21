import TMO.Model.Estimator
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

open TMO ELU

-- The two auxiliary residual vectors are already orthogonal to the primary.
-- Only the first diagonal entry survives at the exact boundary of 25.
noncomputable def sample : Data 3 2 :=
  ![![1, 2, -3], ![5, -4, -1], ![5, -4, -1]]

example : estimate sample 0 25 = 1 / 9 := by
  norm_num [estimate, screening, sample, sampleMean, residualize, center, Fin.sum_univ_succ]

-- Raising the threshold removes the diagonal as well.
example : estimate sample 0 26 = 0 := by
  norm_num [estimate, screening, sample, sampleMean, residualize, center, Fin.sum_univ_succ]

example : estimate sample 2 0 = 0 := estimate_zero _ _
