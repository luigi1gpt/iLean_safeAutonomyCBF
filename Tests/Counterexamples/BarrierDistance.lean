module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.DenselyOrdered

/-! # Exponential decay of a barrier violation need not imply geometric attraction

Counterexample 26 to the inference after (2.10). The trajectory translates
parallel to the boundary of a half-plane in the Euclidean plane.
-/

open Filter Set SafeAutonomyCBF

namespace BarrierDistance

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def b (z : Plane) : ℝ := -z 1 * Real.exp (-z 0)

def field (_ : ℝ × Plane) : Plane := !₂[1, 0]

def x (t : ℝ) : Plane := t • (!₂[1, 0] : Plane) + !₂[0, 1]

theorem smooth (n) : ContDiff ℝ n b := by
  have hp (i : Fin 2) : ContDiff ℝ n (fun z : Plane ↦ z i) :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff
  exact (hp 1).neg.mul (hp 0).neg.exp

theorem solution : IsSolution field x := by
  intro t _
  simpa only [field, one_smul] using!
    (((hasDerivAt_id' t).smul_const (!₂[1, 0] : Plane)).add_const
      (!₂[0, 1] : Plane)).hasDerivWithinAt (s := Ici 0)

theorem value (t : ℝ) : b (x t) = -Real.exp (-t) := by
  simp [b, x]

/-- The derivative in (2.9) gives equality for ε = 1. -/
theorem derivative (t : ℝ) :
    HasDerivWithinAt (fun s ↦ b (x s)) (-b (x t)) (Ici 0) t := by
  simp_rw [value]
  simpa using! (hasDerivAt_id' t).neg.exp.neg.hasDerivWithinAt (s := Ici 0)

theorem violation (t : ℝ) : barrierViolation b (x t) = Real.exp (-t) := by
  rw [barrierViolation, value, neg_neg, max_eq_right (Real.exp_pos _).le]

theorem half_plane : safeSet b = {z : Plane | z 1 ≤ 0} := by
  ext z
  change 0 ≤ -z 1 * Real.exp (-z 0) ↔ z 1 ≤ 0
  rw [mul_nonneg_iff_of_pos_right (Real.exp_pos _), neg_nonneg]

theorem boundary : frontier (safeSet b) = {z : Plane | z 1 = 0} := by
  rw [half_plane]
  change frontier ((fun z : Plane ↦ z 1) ⁻¹' Iic (0 : ℝ)) = _
  rw [← (PiLp.isOpenMap_apply 2 _ 1).preimage_frontier_eq_frontier_preimage
    (PiLp.continuous_apply 2 _ 1), frontier_Iic]
  rfl

/-- The point directly below the trajectory witnesses the upper bound.
Every point in the half-plane is at least one unit below the trajectory. -/
theorem distance_eq_one (t : ℝ) {S : Set Plane} (hp : (!₂[t, 0] : Plane) ∈ S)
    (hS : S ⊆ safeSet b) : Metric.infDist (x t) S = 1 := by
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem hp).trans ?_
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, x, Real.dist_eq]
  · apply (Metric.le_infDist ⟨_, hp⟩).mpr
    intro y hy
    have h : y 1 ≤ 0 := by simpa only [half_plane, mem_ofPred_eq] using hS hy
    refine le_trans ?_ (PiLp.dist_apply_le (x t) y 1)
    rw [Real.dist_eq]
    apply le_trans _ (le_abs_self _)
    simpa [x] using h

theorem distance (t : ℝ) : Metric.infDist (x t) (safeSet b) = 1 :=
  distance_eq_one t (by simp [half_plane]) Subset.rfl

theorem distance_frontier (t : ℝ) : Metric.infDist (x t) (frontier (safeSet b)) = 1 := by
  apply distance_eq_one t (by simp [boundary])
  rw [boundary, half_plane]
  exact fun _ h ↦ le_of_eq h

/-- The actual solution satisfies (2.9) with equality and its violation
tends to zero. Neither the set nor its frontier attracts this solution. -/
theorem separation :
    ContDiff ℝ 1 b ∧ IsSolution field x ∧ x 0 = !₂[0, 1] ∧ b (x 0) < 0 ∧
    (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ b (x s)) (-b (x t)) (Ici 0) t) ∧
    Tendsto (fun t ↦ barrierViolation b (x t)) atTop (nhds 0) ∧
    ¬ Tendsto (fun t ↦ Metric.infDist (x t) (safeSet b)) atTop (nhds 0) ∧
    ¬ Tendsto (fun t ↦ Metric.infDist (x t) (frontier (safeSet b))) atTop (nhds 0) := by
  refine ⟨smooth 1, solution, by simp [x], ?_, fun t _ ↦ derivative t, ?_, ?_, ?_⟩
  · rw [value]
    exact neg_lt_zero.mpr (Real.exp_pos _)
  · exact tendsto_barrierViolation (x := x) (b := b) (a := 0) (d := fun t ↦ -b (x t))
      zero_lt_one (fun t _ ↦ derivative t) (fun t _ ↦ by simp)
  · simp_rw [distance]
    exact fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  · simp_rw [distance_frontier]
    exact fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

end

end BarrierDistance
