/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import TMO.Regret.OracleBank.BankOracle
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Probability.Moments.Covariance

/-!
# Treating each outcome as the primary outcome

Use the exact enumeration of the other outcomes in the simplified
estimator. Relabeling the model preserves all bounds and the target.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory ELU Matrix Finset
namespace TMO

variable {b : Bounds} {n d s m : ℕ}

/-- Preserve the order of all remaining outcomes when putting j first. -/
def primaryOrder (j : Fin (d + 1)) : Equiv.Perm (Fin (d + 1)) :=
  (finSuccEquiv d).trans (finSuccEquiv' j).symm

theorem primaryOrder_zero (j : Fin (d + 1)) : primaryOrder j 0 = j := by
  simp [primaryOrder]

theorem primaryOrder_succ (j : Fin (d + 1)) (k : Fin d) :
    primaryOrder j k.succ = j.succAbove k := by
  simp [primaryOrder]

theorem Correlation.reorder_bounds (R : Correlation b m) (e : Equiv.Perm (Fin m))
    (x : Fin m → ℝ) :
    b.c * (∑ i, x i ^ 2) ≤ (∑ i, ∑ k, x i * R.mat (e i) (e k) * x k) ∧
    (∑ i, ∑ k, x i * R.mat (e i) (e k) * x k) ≤ b.C * (∑ i, x i ^ 2) := by
  let y := fun i ↦ x (e.symm i)
  have he : (∑ i, y i ^ 2) = ∑ i, x i ^ 2 := e.symm.sum_comp (fun i ↦ x i ^ 2)
  have hq : (∑ i, ∑ k, y i * R.mat i k * y k) =
      ∑ i, ∑ k, x i * R.mat (e i) (e k) * x k := by
    rw [← Equiv.sum_comp e (fun i ↦ ∑ k, y i * R.mat i k * y k)]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp e (fun k ↦ y (e i) * R.mat (e i) k * y k)]
    simp [y]
  simpa only [he, hq] using And.intro (R.lower y) (R.upper y)

noncomputable def Correlation.reorder (R : Correlation b m) (e : Equiv.Perm (Fin m)) :
    Correlation b m where
  mat := R.mat.submatrix e e
  psd := R.psd.submatrix e
  diagonal i := R.diagonal (e i)
  lower x := (R.reorder_bounds e x).1
  upper x := (R.reorder_bounds e x).2

noncomputable def orderedData (j : Fin (d + 1)) : Data n d →L[ℝ] Data n d :=
  ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (primaryOrder j k)

theorem orderedData_apply (j : Fin (d + 1)) (Y : Data n d) (k : Fin (d + 1)) :
    orderedData j Y k = Y (primaryOrder j k) := rfl

variable (M : Model b n d s)

noncomputable def Model.withPrimary (j : Fin (d + 1)) : Model b n d s where
  P := M.P.map (orderedData j)
  gaussian := ((IsGaussian.hasGaussianLaw_id (μ := M.P)).map (orderedData j)).isGaussian_map
  mean k := M.mean (primaryOrder j k)
  mean_eq k i := by
    have h : Measurable (fun Y : Data n d ↦ Y k i) := by fun_prop
    rw [integral_map (orderedData j).measurable.aemeasurable h.aestronglyMeasurable]
    exact M.mean_eq (primaryOrder j k) i
  units := M.units
  outcomes := M.outcomes.reorder (primaryOrder j)
  proportional k l i r := by
    have h (u : Fin (d + 1)) (v : Fin n) : Measurable (fun Y : Data n d ↦ Y u v) := by fun_prop
    rw [covariance_map_fun (h k i).aestronglyMeasurable (h l r).aestronglyMeasurable
      (orderedData j).measurable.aemeasurable]
    exact M.proportional (primaryOrder j k) (primaryOrder j l) i r
  sparsity_pos := M.sparsity_pos
  sparsity_lt := M.sparsity_lt
  sparse := M.sparse
  balance := M.balance

theorem Model.withPrimary_target (j : Fin (d + 1)) : (M.withPrimary j).V = M.V := rfl

theorem estimate_ordered (j : Fin (d + 1)) (δ : ℝ) (Y : Data n d) :
    estimate (orderedData j Y) 0 δ = estimate Y j δ := by
  simp only [estimate, screening, Fin.zero_succAbove, orderedData_apply, primaryOrder_zero,
    primaryOrder_succ]
  rfl

theorem Model.oracle_ordered (j : Fin (d + 1)) (Y : Data n d) :
    (M.withPrimary j).populationOracle (orderedData j Y) = M.bankResidual j Y := by
  funext k i
  simp only [populationOracle, bankResidual, regressCols, withPrimary, Correlation.reorder,
    Matrix.submatrix_apply, orderedData_apply, primaryOrder_zero, primaryOrder_succ]

theorem Model.populationEstimate_ordered (j : Fin (d + 1)) (δ : ℝ) (Y : Data n d) :
    (M.withPrimary j).populationEstimate δ (orderedData j Y) = M.bankEstimate j δ Y := by
  rw [← (M.withPrimary j).bankEstimate_zero]
  simp only [bankEstimate, bankResidual_zero, M.oracle_ordered, orderedData_apply,
    primaryOrder_zero]

end TMO
