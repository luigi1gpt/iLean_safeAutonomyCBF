module

import Examples.RobotSampled
import all Tests.RobotTurn
import all Tests.Counterexamples.RobotObjective
import all Tests.Counterexamples.RobotEffort
import all Tests.Counterexamples.RobotEffortFlow
import all Tests.Counterexamples.RobotEffortInterval

/-! # Section 3.5. Exercise the two sampled theorems and their limits

A neutral request admits a complete optimal execution in both models.
The moving first hold of counterexample 55 stays symmetric even as a
speed row fails. A different request can cause immediate rotation.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.SampledData
open Examples.Unicycle Examples.Robot RobotObjective RobotTests

namespace RobotSampledTests

noncomputable section

def clock := Schedule.periodic 0 step (by norm_num [step])

theorem covers : clock.Covers (Ici 0) := by
  have h := clock.covers_of_tendsto (Schedule.periodic_tendsto _ _ _)
  simpa [clock, Schedule.periodic] using h

def stopped (_ : ℕ) (_ : ℝ) := initial
def stoppedAug (_ : ℕ) (_ : ℝ) := initialAug
def idle (_ : ℕ) : Input := (0, 0)

theorem ordinary_run : IsHeldExecution clock (sys mass) idle stopped := by
  refine ⟨fun _ ↦ mem_univ _, fun n t _ ↦ ?_, fun _ ↦ rfl⟩
  rw [closedLoop, dynamics]
  simpa [stopped, flow, idle, initial, V, yaw] using!
    (hasDerivAt_const t initial).hasDerivWithinAt
      (s := Icc (clock.tick n) (clock.tick (n + 1)))

theorem integral_run : IsHeldExecution clock (augmented mass) idle stoppedAug := by
  refine ⟨fun _ ↦ mem_univ _, fun n t _ ↦ ?_, fun _ ↦ rfl⟩
  rw [closedLoop, augmented_dynamics]
  simpa [stoppedAug, flow, idle, initialAug, initial, V, yaw] using!
    (hasDerivAt_const t initialAug).hasDerivWithinAt
      (s := Icc (clock.tick n) (clock.tick (n + 1)))

theorem sampled_optima :
    SampleOptima clock ordinaryQP (fun _ ↦ neutral) (fun _ ↦ rateEffort) idle stopped ∧
    SampleOptima clock integralQP (fun _ ↦ neutral) (fun _ ↦ rateEffort) idle stoppedAug := by
  constructor
  · exact fun n ↦ ⟨by simp [neutral], rate_penalizes, 0,
      (neutral_unique (clock.tick n) _).1.mpr rfl⟩
  · exact fun n ↦ ⟨by simp [neutral], rate_penalizes, 0,
      (neutral_unique (clock.tick n) _).2.mpr rfl⟩

/-- The same neutral test verifies both interfaces on the entire ray. -/
theorem both_unreachable :
    (∀ t ∈ Ici (0 : ℝ), (clock.hold idle t).1 = 0 ∧
      Examples.Robot.Symmetric (clock.stitch stopped t) ∧ Separated (clock.stitch stopped t)) ∧
    (∀ t ∈ Ici (0 : ℝ), (clock.hold idle t).1 = 0 ∧ Examples.Robot.Symmetric
      (clock.stitch stoppedAug t).1 ∧ Separated (clock.stitch stoppedAug t).1) := by
  have hc : 0 ≤ margin radiusBound initial := by
    rw [margin, initial_radius]; norm_num [radiusBound]
  exact ⟨ordinary_unreachable ordinary_run rfl sampled_optima.1 (fun _ _ _ ↦ hc) covers,
    integral_unreachable integral_run rfl sampled_optima.2 (fun _ _ _ ↦ hc) covers⟩

/-- The physical state need not be stationary. The initial optimum from
counterexample 55 keeps the axis even after losing the lower speed row. -/
theorem moving_on_axis {t : ℝ} (ht : t ∈ Ioc 0 step) :
    Examples.Robot.Symmetric (RobotEffort.path (-2) t).1 ∧
    0 < V (RobotEffort.path (-2) t).1 ∧
    RobotEffort.speedRow (RobotEffort.path (-2) t) (-2) < 0 := by
  have h₀ : Examples.Robot.Symmetric (RobotEffort.path (-2) 0).1 := by
    rw [RobotEffort.path_start]; exact initial_symmetric
  have hw : ((0, -2) : Input).1 = 0 :=
    initial_symmetric.integral_zero noncentral (by simp [neutral])
      (hold_penalizes step 1 (by norm_num [step])) integrated_optimal
  exact ⟨integral_segment (RobotEffort.path_solution _) h₀ hw t (Ioc_subset_Icc_self ht),
    RobotEffort.speed_pos ht, RobotEffort.immediate_failure ht.1⟩

/-- Nonzero optimal steering breaks symmetry while the robot remains safe. -/
theorem off_axis_orientation {t : ℝ} (ht : t ∈ Ioc 0 step) :
    ¬ Examples.Robot.Symmetric (rotation t) ∧ margin radiusBound (rotation t) = 30 ∧
    (ordinaryQP t (rotation t) turnRequest rateEffort).IsOptimal ((0.1, 0), 0.1) ∧
    (integralQP t (rotation t, 0) turnRequest rateEffort).IsOptimal ((0.1, 0), 0.1) :=
  ⟨fun hz ↦ (rotation_positive ht.1).1.ne' hz.2.2,
    (rotation_limits (Ioc_subset_Icc_self ht)).2.2.1, rotation_optimal (Ioc_subset_Icc_self ht)⟩

end
end RobotSampledTests
