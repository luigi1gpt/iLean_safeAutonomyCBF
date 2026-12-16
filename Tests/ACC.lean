module

import Examples.ACCFeasibility
import Mathlib.Tactic.NormNum

/-! # Initial data for adaptive cruise control in Section 3.3

The constants are exact real numbers. Both first levels are positive and
the full physical input interval satisfies both HOCBF rows initially.
None of these pointwise statements asserts feasibility at later times.
-/

open Set SafeAutonomyCBF Examples.ACC Examples.ACC.Book

namespace ACCInitialData

noncomputable section

abbrev car := sys vp (-limit) limit

theorem parameters :
    limit = 3.924 ∧ (1 / 50 : ℝ) = 0.02 ∧
    gap δ initial = 90 ∧ rel vp initial = -6.11 ∧ step = 1 / 10 := by
  norm_num [limit, gap, rel, δ, initial, vp, step]

theorem linear_initial (a : ℝ) :
    output δ (a, initial) = 90 ∧
    car.hocbfPsi (output δ) (linear 1) 1 (a, initial) = 83.89 ∧
    initial ∈ car.hocbfRegion (output δ) (linear 1) 2 a ∧
    linearBound vp δ 1 initial = 77.78 := by
  rw [linear_first, linear_region]
  norm_num [output, linearBound, rel, gap, vp, δ, initial]

theorem quadratic_initial (a : ℝ) :
    output δ (a, initial) = 90 ∧
    car.hocbfPsi (output δ) (quadratic (1 / 50)) 1 (a, initial) = 155.89 ∧
    initial ∈ car.hocbfRegion (output δ) (quadratic (1 / 50)) 2 a ∧
    quadraticBound vp δ (1 / 50) initial = 464.037842 := by
  rw [quadratic_first, quadratic_region]
  norm_num [output, quadraticBound, rel, gap, vp, δ, initial]

/-- Every allowed input passes both the recursive and printed rows at the book state. -/
theorem initial_inputs (a : ℝ) :
    car.hocbfInputs (output δ) (linear 1) 2 (a, initial) = car.inputs ∧
    car.bookInputs (output δ) (linear 1) 2 (a, initial) = car.inputs ∧
    car.hocbfInputs (output δ) (quadratic (1 / 50)) 2 (a, initial) = car.inputs ∧
    car.bookInputs (output δ) (quadratic (1 / 50)) 2 (a, initial) = car.inputs := by
  rw [linear_inputs, linear_book_inputs, quadratic_inputs, quadratic_book_inputs]
  have hl : limit ≤ linearBound vp δ 1 initial := by
    rw [(linear_initial a).2.2.2, parameters.1]
    norm_num
  have hq : limit ≤ quadraticBound vp δ (1 / 50) initial := by
    rw [(quadratic_initial a).2.2.2, parameters.1]
    norm_num
  rw [min_eq_left hl, min_eq_left hq]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Concrete common witness for the two choices of gains. -/
theorem initial_zero (a : ℝ) :
    (0 : ℝ) ∈ car.hocbfInputs (output δ) (linear 1) 2 (a, initial) ∧
    (0 : ℝ) ∈ car.hocbfInputs (output δ) (quadratic (1 / 50)) 2 (a, initial) := by
  rw [(initial_inputs a).1, (initial_inputs a).2.2.1]
  have h : (0 : ℝ) ∈ Icc (-limit) limit := by norm_num [limit]
  exact ⟨h, h⟩

/-- Both pointwise tests agree with the Chapter 2 joint feasibility predicate. -/
theorem initial_joint :
    IsJointlyFeasible car.inputs (fun _ : Unit ↦ Iic (linearBound vp δ 1 initial)) ∧
    IsJointlyFeasible car.inputs (fun _ : Unit ↦ Iic (quadraticBound vp δ (1 / 50) initial)) := by
  exact ⟨(linear_joint_iff vp (-limit) limit δ 1 0 initial).mpr ⟨0, (initial_zero 0).1⟩,
    (quadratic_joint_iff vp (-limit) limit δ (1 / 50) 0 initial).mpr ⟨0, (initial_zero 0).2⟩⟩

/-- At equality in the feasibility test only the strongest admissible braking remains. -/
theorem linear_singleton (a : ℝ) :
    (17.89, 14.076) ∈ car.hocbfRegion (output δ) (linear 1) 2 a ∧
    linearBound vp δ 1 (17.89, 14.076) = -limit ∧
    car.hocbfInputs (output δ) (linear 1) 2 (a, 17.89, 14.076) = {-limit} := by
  have hc : linearBound vp δ 1 (17.89, 14.076) = -limit := by
    norm_num [linearBound, rel, gap, vp, δ, limit]
  refine ⟨?_, hc, ?_⟩
  · rw [linear_region]
    norm_num [gap, rel, δ, vp]
  · rw [linear_inputs, hc, min_eq_right (show -limit ≤ limit by norm_num [limit]), Icc_self]

end

end ACCInitialData
