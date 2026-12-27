module

import all Tests.Counterexamples.VectorTrigger
import all Tests.Counterexamples.RobustVectorTrigger
import ILeanSafeAutonomyCBF.EventDriven.Safety
import ILeanSafeAutonomyCBF.EventDriven.Extrema
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The corrected event rule on the actual system of counterexample 147

The two proofs use the certified row and the plant run. Neither supplies
the already known safety of a prefix as a hypothesis.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven SafeAutonomyCBF.ModelMatching
open Counterexamples.VectorTrigger Counterexamples.RobustVectorTrigger

namespace RobustHoldTests

noncomputable section

def u (_ : Unit) : ℝ := 1

theorem unit_command : command (fun _ ↦ (1 : ℝ)) u = 1 := by
  simp [command, u]

theorem hold (b : ℝ) :
    IsJointRunOn (field plant) model (fun _ ↦ command (fun _ ↦ 1) u) x y (Icc 0 b) := by
  rw [unit_command]
  exact ⟨fun t ht ↦ joint_run.admissible t ht.1,
    fun t _ ↦ (plant_deriv t).hasDerivWithinAt, fun t _ ↦ (model_deriv t).hasDerivWithinAt⟩

theorem velocity (b : ℝ) :
    ContinuousOn (fun t ↦ field plant (x t) (command (fun _ ↦ 1) u)) (Icc 0 b) := by
  simp only [unit_command, plant_field, x]
  fun_prop

theorem monitor_eq :
    observe C.c (field plant) model x y (command (fun _ ↦ 1) u) 0 C.w C.v C.s = M := by
  rw [unit_command]
  exact actual_monitor

theorem start : 0 ≤ C.b (x 0) := by
  norm_num [C, coord, x]

/-- The component hit at 1/2 is included, with the original held command. -/
theorem first_hold : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
    0 ≤ C.b (x t) ∧ 0 ≤ rate (field plant) C.b (x t) 1 + C.b (x t) := by
  have h := theorem71_on_hold (x := x) (y := y) (a := 0) (b := 1 / 2) (u := u)
    tight minimum_effort.2.1.ge rfl rfl both_output
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) start (hold _) (velocity _)
    (by rw [monitor_eq]; exact initial.2.2) (by rw [monitor_eq]; exact first_component)
  simpa only [unit_command, id_eq] using h

/-- The joint bound in Remark 7.1 is attained at the same point as the
three separate extrema, so the missed event cannot be blamed on splitting. -/
theorem joint_min : IsLeast (C.base model id '' C.points) (R.f + R.k + R.d) := by
  let q : State × State × State := (0, 0, (-1, 0))
  refine ⟨⟨q, ?_, ?_⟩, ?_⟩
  · refine ⟨⟨mem_univ _, ?_⟩, ?_, ?_, ?_⟩
    · rintro (_ | _) <;> norm_num [C, q, y, M, coord]
    · rintro (_ | _) <;> norm_num [C, q, M, coord]
    · norm_num [C, q, coord]
    · rintro (_ | _) <;> norm_num [C, q, M, coord]
  · unfold Cell.base Cell.drift Cell.comparison Cell.noise
    rw [show C.b = coord false from rfl, (coord false).hasFDerivAt.fderiv]
    norm_num [q, R, model, coord]
  · rintro _ ⟨p, hp, rfl⟩
    exact tight.separate.base p hp

theorem common_witness : ∃ q ∈ C.points,
    C.drift model q = R.f ∧ C.comparison id q = R.k ∧ C.noise q = R.d :=
  (tight.sum_eq_joint_iff joint_min).mp rfl

/-- Stop at 1/4, before the first contact. This uses the joint certificate
and no terminal contact assumption. -/
theorem truncated_hold : ∀ t ∈ Icc (0 : ℝ) (1 / 4),
    0 ≤ C.b (x t) ∧ 0 ≤ rate (field plant) C.b (x t) 1 + C.b (x t) := by
  have hn : ∀ t ∈ Ioc (0 : ℝ) (1 / 4), ¬ M.Hit t :=
    fun t ht ↦ first_component.2.2 t ⟨ht.1, ht.2.trans_lt (by norm_num)⟩
  have h := (tight.joint joint_min).no_hit (x := x) (y := y) (a := 0) (b := 1 / 4)
    (u := u) minimum_effort.2.1.ge rfl rfl both_output.1
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) start (hold _) (velocity _)
    (by rw [monitor_eq]; exact initial.2.2) (by rw [monitor_eq]; exact hn)
  simpa only [unit_command, id_eq] using h

theorem actual_residual (t : ℝ) :
    rate (field plant) C.b (x t) 1 + C.b (x t) = 1 - t - t ^ 2 := by
  rw [rate, plant_field, show C.b = coord false from rfl, (coord false).hasFDerivAt.fderiv]
  change 1 - 2 * t + (1 - 1) * t ^ 2 + (t - t ^ 2) = _
  ring

end

end RobustHoldTests
