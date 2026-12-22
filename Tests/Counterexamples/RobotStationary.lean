module

import Examples.RobotDiskDetour
import Examples.RobotDiskStop
import ILeanSafeAutonomyCBF.Learning.Horizon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 100. A reachable goal missed by every optimal replay

The physical detour reaches (45, 28) after 39 + 15π/2 seconds. The baseline
QP permits its initial turn but uniquely prefers to stay at rest. The
failure to reach the goal persists on windows long enough for the detour.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning Examples.RobotDisks
open scoped Real

namespace RobotStationaryCounterexample

noncomputable section

def rest : Trial State Input := ⟨fun _ ↦ trap, fun _ ↦ (0, 22.5)⟩

theorem stationary : O.Stationary () none trap (0, 22.5) where
  field := trap_field
  optimal i := (stopped_optimal (O.τ.tick i) _).mpr rfl
  forced i w hw := congrArg Prod.fst ((stopped_optimal (O.τ.tick i) w).mp hw)

theorem window (n : ℕ) : O.Window () none trap rest n := stationary.window n

/-- In particular the screened SP1 trial completes all sixty holds. -/
theorem solves : ({ O with initial := trap } : Online Unit State Input Bool).Solves () rest :=
  ⟨trap_initial, rfl, (window 60).optimal, (window 60).ode⟩

theorem sixty : O.feedbackLabel () 60 none trap 1 60 ∧ O.HasQPPath () 60 trap := by
  have h : O.feedbackLabel () 60 none trap 1 60 := stationary.label (by decide)
  exact ⟨h, Online.feedbackLabel_none_iff.mp ⟨60, h⟩⟩

/-- The state remains safe and thirty units west of the goal at every
real time in each closed window, for every optimizer and ODE selection. -/
theorem fixed {n : ℕ} {r : Trial State Input} (h : O.Window () none trap r n) :
    ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick n), r.x t = trap ∧ Safe (r.x t) ∧
      45 - (r.x t).1 = 30 ∧ ((r.x t).1, (r.x t).2.1) ≠ (45, 28) := by
  intro t ht
  rw [stationary.fixed h t ht]
  exact ⟨rfl, trap_safe, by norm_num [trap, axis], by norm_num [trap, axis]⟩

/-- The first turn of the detour is feasible and costs exactly 1/25
more than staying at rest, at identical slack. -/
theorem turn (t : ℝ) :
    (O.problem () (t, trap)).Feasible (!₂[0.2, 0], 22.5) ∧
    S.f trap + S.g trap !₂[0.2, 0] = (0, 0, 0.2, 0) ∧
    (O.problem () (t, trap)).cost (!₂[0.2, 0], 22.5) =
      (O.problem () (t, trap)).cost (0, 22.5) + 1 / 25 := by
  refine ⟨(trap_turn t).1, (trap_turn t).2, ?_⟩
  change ‖(!₂[0.2, 0] : Input)‖ ^ 2 + 1 * 22.5 ^ 2 =
    ‖(0 : Input)‖ ^ 2 + 1 * 22.5 ^ 2 + 1 / 25
  rw [norm_sq, norm_zero]
  norm_num

/-- A positive label and a safe physical route to the goal coexist
with failure of all optimal executions even over the route's duration. -/
theorem counterexample :
    O.feedbackLabel () 60 none trap 1 60 ∧
    (O.problem () (O.τ.tick 0, trap)).Feasible (!₂[0.2, 0], 22.5) ∧
    Route (39 + 15 * π / 2) trap (45, 28, -(π / 2), 0) ∧
    ∃ n, 39 + 15 * π / 2 ≤ O.τ.tick n ∧ O.Window () none trap rest n ∧
      ∀ r, O.Window () none trap r n → ∀ t ∈ Icc (0 : ℝ) (39 + 15 * π / 2),
        ((r.x t).1, (r.x t).2.1) ≠ (45, 28) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (10 * (39 + 15 * π / 2))
  have ht : 39 + 15 * π / 2 ≤ O.τ.tick n := by rw [tick]; linarith
  refine ⟨sixty.1, (turn _).1, detour, n, ht, window n, ?_⟩
  intro r hr t h
  have h0 : O.τ.tick 0 = 0 := by norm_num [tick]
  exact (fixed hr t ⟨h0.le.trans h.1, h.2.trans ht⟩).2.2.2

end
end RobotStationaryCounterexample
