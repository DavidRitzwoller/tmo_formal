/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import TMO.Regret.FeasibleTransfer.TransferVariance
public import TMO.Regret.Calibration.BankCalibration

/-!
# Theorem 5.1. Consistent Regret Minimization

Both conclusions concern the selector at the true endpoints. The rate
in both displays uses the largest absolute-bias minimizer. The benchmark
in the second display is the minimum of relative RMSE over the same grid.
-/

@[expose] public section
open ELU Filter
namespace TMO

variable {b : Bounds} {T : Type*} {g : ℕ} {A : ModelArray b T} {l : Filter T}

/-- The simultaneous calibration event for a fixed grid. -/
theorem RegretRates.calibration (h : RegretRates A l) (G : Grid g) :
    A.Calibration l G :=
  h.calibration_of_bank G (h.bank_bounds G)

/-- Theorem 5.1, `thm: relative bias regret`. The two conclusions are
`eq: relative bias regret bound` and `eq: relative risk regret bound`.
See `Model.minimum_gridRisk` for the minimum in the second conclusion. -/
theorem consistent_regret_minimization (h : RegretRates A l) (G : Grid g) :
    IsBigOp (fun t ↦ (A.law t).P) l (fun t Y ↦
      (|(A.law t).gridBias G ((A.law t).selector G Y)| -
        |(A.law t).gridBias G ((A.law t).biasOracle G)|) / (A.law t).V)
      (fun t ↦ (A.law t).regretBound G) ∧
    IsBigOp (fun t ↦ (A.law t).P) l (fun t Y ↦
      (A.law t).gridRisk G ((A.law t).selector G Y) -
        (A.law t).gridRisk G ((A.law t).riskOracle G))
      (fun t ↦ (A.law t).regretBound G) :=
  regret_of_calibration h G (h.calibration G)

end TMO
