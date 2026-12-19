module

import Examples.ACCOptimalTarget
import all Tests.ACCOptimalTarget
import all Tests.ACCQP
import all Tests.ACCTracking
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! # Counterexample 79: strict compatibility without finite-time attainment

For the gain pair of Fig. 4.8, the speed cap strictly exceeds the target.
A continuously compensated feasible path hits it. No physical QP run with
the force held for 0.1 s does, even between samples.
-/

open Set SafeAutonomyCBF
open Examples.ACC (output)
open Examples.ACCResistance Examples.ACCResistance.Optimal
open ACCTrackingTests

namespace Counterexamples.ACCOptimalTarget

noncomputable section

theorem gains_ok : Gains (1 / 2) 1 := by constructor <;> norm_num

theorem optimal_first {d : ℕ → ℝ × ℝ} {r : ℕ → ℝ → ℝ × ℝ} (h : Run (1 / 2) 1 d r) :
    (d 0).1 = 6474.6 := by
  have ho := h.optimal 0
  rw [h.start] at ho
  rw [(ACCPointTests.first_unique gains_ok.pos gains_ok.qpos (by norm_num) _).mp ho]
  norm_num [ACCPointTests.firstDecision]

/-- Even at time zero no slack makes the continuous comparison force optimal. -/
theorem different_force :
    push (0, initial) = 2514.1 ∧
    ∀ δ, ¬ (qp (1 / 2) 1 initial).IsOptimal (push (0, initial), δ) := by
  have hp : push (0, initial) = 2514.1 := by
    norm_num [push, Model.movingResistance, initial, table]
  refine ⟨hp, fun δ h ↦ ?_⟩
  have he := congrArg Prod.fst
    ((ACCPointTests.first_unique gains_ok.pos gains_ok.qpos (by norm_num) _).mp h)
  norm_num [hp, ACCPointTests.firstDecision] at he

/-- The positive witness uses continuous force compensation on the same
time interval, initial state and pointwise constraints. -/
def ContinuousArrival : Prop :=
  ∃ (k : ℝ × ℝ × ℝ → ℝ) (x : ℝ → ℝ × ℝ), x 0 = initial ∧ x 12 = (desired, 86.68) ∧
    Continuous k ∧ k (0, initial) = 2514.1 ∧ IsSolutionOn (table.system.closedLoop k) x (Icc 0 12) ∧
    ∀ t ∈ Icc (0 : ℝ) 12, 0 < (x t).1 ∧ (x t).1 < table.speedLimit (1 / 2) 1 ∧
      x t ∈ table.system.hocbfRegion (output table.l₀) (gains (1 / 2) 1) 2 t ∧
      ∃ δ, (qp (1 / 2) 1 (x t)).Feasible (k (t, x t), δ)

theorem push_continuous : Continuous push := by
  unfold push Model.movingResistance
  fun_prop

theorem arrival : ContinuousArrival :=
  ⟨push, run, reach.1, reach.2.1, push_continuous, different_force.1, reach.2.2⟩

theorem counterexample79 :
    table.speedLimit (1 / 2) 1 = 25.662 ∧ desired < table.speedLimit (1 / 2) 1 ∧
    ContinuousArrival ∧ (∃ d r, Run (1 / 2) 1 d r) ∧
    (∀ d r, Run (1 / 2) 1 d r →
      (d 0).1 = 6474.6 ∧ (∀ t ≥ 0, (clock.stitch r t).1 < desired) ∧
      ∀ t ∈ Icc (0 : ℝ) 12, 0.045 < desired - (clock.stitch r t).1) ∧
    ¬ ∃ d r, Run (1 / 2) 1 d r ∧ ∃ t ≥ 0, (clock.stitch r t).1 = desired := by
  obtain ⟨hex, hall⟩ := Tests.ACCOptimalTarget.check gains_ok
  refine ⟨figure_limits.2.2.2.2.1, figure_limits.2.2.2.2.2, arrival, hex, ?_, ?_⟩
  · intro d r h
    exact ⟨optimal_first h, (hall d r h).1, (hall d r h).2.1⟩
  · rintro ⟨d, r, h, t, ht, he⟩
    exact (hall d r h).1 t ht |>.ne he

end
end Counterexamples.ACCOptimalTarget
