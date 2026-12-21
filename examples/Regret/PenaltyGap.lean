import TMO.Regret.Calibration.PenaltyCalibration

open TMO
open Real ELU

-- If the reference mean equals the sample mean and the empirical
-- spread covers S², the penalty absorbs a positive fraction of S.
example {m : ℕ} (hm : 0 < m) (x q : Fin m → ℝ)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (a S : ℝ) (hS : 0 ≤ S)
    (hv : S ^ 2 ≤ sampleMean (fun i ↦ center x i ^ 2))
    (ha : |a - sampleMean x| ≤ 3 * S) :
    penaltyGap 3 1 / 2 * S ≤ sampleMean x - (a - weightedRMS q (fun i ↦ x i - a)) := by
  have hh := weightedRMS_coercive (e := 0) (u := sampleMean x)
    hm hq x zero_lt_one hS ha (by
      rw [one_mul, max_eq_left (sub_nonpos.mpr hv)]
      simp only [sub_self, abs_zero, sqrt_zero, add_zero]
      exact mul_nonneg (by have := penaltyGap_pos zero_lt_one 3; positivity) hS)
  simpa only [sub_zero] using hh
