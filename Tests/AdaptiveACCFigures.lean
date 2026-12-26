module

import Examples.PACBFHoldData
import Examples.RACBFBraking
import Examples.RACBFFullPolicy
import Examples.RACBFHoldData
import Examples.RACBFPolicy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # ACC parameter checks for Figures 6.2–6.3 and 6.8–6.10

The two ordered lists are manual transcriptions of the constant-road
legends. The decreasing road is a separate time-dependent input box.
The checks concern model consequences of these data. The plotted paths
and approximate initial heights in Figure 6.8 are not observations in Lean.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF Examples
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model)
open Examples.PACBFForce (start)
open Examples.PACBFACC (noisyRoad tick)
open Examples.RACBFBraking (constant)

namespace Tests.AdaptiveACCFigures

noncomputable section

def pacRoads : List ℝ := [40 / 100, 35 / 100, 30 / 100, 26 / 100, 23 / 100]
def racRoads : List ℝ := [35 / 100, 30 / 100, 26 / 100, 23 / 100]

theorem road_numbers :
    pacRoads.tail = racRoads ∧ pacRoads[1]? = some (35 / 100) ∧
    racRoads[1]? = some (30 / 100) ∧ 33 / 100 ∉ pacRoads := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  norm_num [pacRoads]

/-- The same road has different indices. Check the actual physical box,
the plotted ordinate, and the net acceleration at the Chapter 6 speed. -/
theorem road_two (t : ℝ) :
    let B := constant (35 / 100) (by norm_num)
    B.lower t = -5665275 / 1000 ∧
    table.forcePerMass (B.lower t) = -34335 / 10000 ∧
    table.forcePerMass (B.upper t) = 3924 / 1000 ∧
    table.resistance start.1 = 2001 / 10 ∧
    table.acceleration start.1 (B.lower t) =
      table.forcePerMass (B.lower t) - 667 / 5500 := by
  norm_num [constant, ForceBounds.lower, ForceBounds.upper, PACBFForce.limits, start,
    table, Model.forcePerMass, Model.acceleration, Model.resistance, Real.sign_of_pos]

/-- All five coefficients allow the specified PACBF controller with
the library's half-amplitude budget. The controller need not be optimal. -/
theorem pac_roads {c : ℝ} (hc : c ∈ pacRoads) :
    ∃ hp : 0 < c, let B := constant c hp
      Program.RobustRun (PACBFACC.stages B (Real.exp (-12))) PACBFACC.policy PACBFACC.flow
        (PACBFACC.good B (Real.exp (-12))) (1 / 10) 300 0 start := by
  have lo : 23 / 100 ≤ c := by
    simp only [pacRoads, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hp : 0 < c := by linarith
  refine ⟨hp, PACBFACC.all_steps _ ?_ _ _⟩
  intro t
  norm_num [constant, ForceBounds.lower, ForceBounds.upper, PACBFForce.limits, table]
  linarith

/-- The initial vehicle data, horizon and the two separate RACBF
experiments, including their control and slack cost coefficients. -/
theorem settings :
    start = (20, 100) ∧ gap table.l₀ start = 90 ∧ rel table.vp start = -611 / 100 ∧
    ACCResistance.step = 1 / 10 ∧ tick 300 = 30 ∧
    RACBFHold.init = (start, 3, 0) ∧ noisyRoad.brake 0 = 23 / 100 ∧
    PACBFHold.η = Real.exp (-12) ∧
    PACBFHold.Q.cost = PACBFACC.cost (Real.exp (-12)) ∧
    (RACBFACC.point noisyRoad 0 0 0 start 3 0).cost = RACBFACC.cost (Real.exp (-4)) (1 / 2) ∧
    (RACBFACC.comparison noisyRoad 0 4 (9 / 10) start 3 0).cost =
      RACBFACC.cost (5 / 1000) (495 / 1000) ∧
    RACBFHold.Q = RACBFFull.program noisyRoad 0 start := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    norm_num [start, gap, rel, table, tick]

/-- For the first weight set and zero tightening, every trial r in
[3,6] permits a complete initial decision on all four constant roads. -/
theorem nominal_trials {c r : ℝ} (hc : c ∈ racRoads) (hr : r ∈ Icc (3 : ℝ) 6) :
    ∃ hp : 0 < c, (RACBFACC.point (constant c hp) 0 0 0 start r 0).Feasible
      (RACBFACC.command start r 0 0 0) := by
  have hp : 0 < c := by
    simp only [racRoads, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨hp, (RACBFACC.command_iff ..).mpr ⟨(constant c hp).zero_mem _, ?_, ?_⟩⟩
  · unfold RACBF.Gap.aux
    linarith [hr.1]
  · norm_num [RACBF.Gap.main, start, rel, gap, table, Model.acceleration,
      Model.resistance, Real.sign_of_pos]
    linarith [hr.2]

/-- A sensitivity test with the full disturbance rectangle and the
library's corrected gain. It does not assign initial data to curves. -/
def first (k r : ℝ) :=
  RACBF.Gap.level k 4 (gap table.l₀ start) (rel table.vp start) r 0

theorem full_gain (r : ℝ) :
    (0 ≤ first RACBFHold.k r ↔ r ≤ 23 / 4) ∧
    first (1 / 10) 3 = -141 / 100 ∧
    first RACBFHold.k 3 = 33 / 100 ∧ first RACBFHold.k 4 = 21 / 100 ∧
    first RACBFHold.k 6 = -3 / 100 := by
  norm_num [first, RACBFHold.k, RACBF.Gap.level, start, gap, rel, table]
  constructor <;> intro h <;> linarith

/-- Separate the two objective choices from the change in the first
gain. The second objective alone does not change the hard domain. -/
theorem comparison (B : ForceBounds) (i : ℕ) (x : ℝ × ℝ) (r q ρ σ : ℝ) :
    (RACBFACC.comparison B (tick i) ρ σ x r q).domain =
      (RACBFACC.point B (tick i) ρ σ x r q).domain ∧
    RACBFPolicy.stages B r i x =
      RACBFACC.gained (1 / 10) (Real.exp (-4)) (1 / 2) 3 (1 / 10) B (tick i)
        2 (9 / 20) x r 0 ∧
    RACBFACC.comparison B (tick i) ρ σ x r q =
      RACBFACC.gained (1 / 10) (5 / 1000) (495 / 1000) 3 (1 / 10) B (tick i) ρ σ x r q ∧
    RACBFFull.stages B i x =
      RACBFACC.gained (3 / 25) (5 / 1000) (495 / 1000) 3 (1 / 10) B (tick i)
        4 (9 / 10) x 3 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

end
end Tests.AdaptiveACCFigures
