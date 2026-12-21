import ELU.Statistics.Selection.IndicatorMatrix
import ELU.Statistics.Selection.QuadraticMixture
import TMO.Regret.Calibration.ContrastLoss
import ELU.Probability.Conditional.GridMoment

open TMO
open MeasureTheory ProbabilityTheory Matrix ELU

-- All contrasts can be dependent. For instance, the same common
-- random shock can be present in each of the auxiliary estimates.
example {m : ℕ} (hm : 0 < m) (x y : ℝ) (q : Fin m → ℝ) (hq : ∀ i, 1 / 2 ≤ q i) :
    (|y| + weightedRMS q (fun _ ↦ x - y)) ^ 2 ≤ 8 * x ^ 2 + 10 * y ^ 2 := by
  refine (contrastLoss_bound hm (by norm_num) hq (fun _ ↦ x) y y).trans_eq ?_
  rw [contrastLoss, sampleMean_const hm]
  ring
