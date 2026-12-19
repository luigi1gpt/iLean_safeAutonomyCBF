module

import Examples.ACCCost
import all Tests.ACCQP
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The same admissible class supports both first-hold comparisons -/

open Set MeasureTheory SafeAutonomyCBF
open Examples.ACCResistance Examples.ACCResistance.Cost

namespace ACCCostTests

noncomputable section

def best : ℝ × ℝ := (table.upper, 852387 / 275)

theorem unique (z : ℝ × ℝ) : (point initial).IsOptimal z ↔ z = best := by
  have h := (ACCPointTests.five_cases z).2.1
  simpa only [point, ACCPointTests.qp, ACCPointTests.firstDecision, best, limits.2] using h

theorem optimal : (point initial).IsOptimal best := (unique best).mpr rfl

theorem matrix :
    IsMinOn (table.matrixCost penalty initial) (point initial).feasibleSet best :=
  (fixed_state optimal.1).mpr optimal

/-- For either hold, a continuous slack supplies the very same physical rows. -/
theorem common {y : ℝ → ℝ × ℝ} {u : ℝ} (h : Admissible y u) :
    IntegrableEffort y u ∧ ContinuousOn (slack y u) (Icc 0 step) ∧
    ∀ t ∈ Icc 0 step,
      table.matrixRows 1 2 desired rate (y t) .physical (u, slack y u t) :=
  ⟨h.integrable, h.slack_continuous, fun t ht ↦
    (table.physical_feasible 1 2 desired rate penalty positive.2.2.1.le (y t) _).mpr
      (h.with_slack t ht)⟩

theorem first_slack {y : ℝ → ℝ × ℝ} (h : Admissible y table.upper) :
    (table.upper, slack y table.upper 0) = best := by
  rw [slack, h.start]
  norm_num [best, Model.soft, initial, desired, rate, Model.acceleration, Model.resistance,
    Real.sign_of_pos, table, Model.upper]

theorem cruise_slack : slack cruise 39.1 0 = 3240 := by
  rw [slack, cruise_admissible.start]
  norm_num [Model.soft, initial, desired, rate, Model.acceleration, Model.resistance,
    Real.sign_of_pos, table]

theorem cruise_feasible : (point initial).Feasible (39.1, 3240) := by
  have h := cruise_admissible.with_slack 0 (left_mem_Icc.mpr positive.2.2.2.le)
  rwa [cruise_admissible.start, cruise_slack] at h

/-- Every slack for the cruise force is strictly worse in the initial QP. -/
theorem strict_point (δ : ℝ) (hd : (point initial).Feasible (39.1, δ)) :
    (point initial).cost best < (point initial).cost (39.1, δ) := by
  apply lt_of_le_of_ne (optimal.2 _ hd)
  intro he
  have ho : (point initial).IsOptimal (39.1, δ) :=
    ⟨hd, fun z hz ↦ he ▸ optimal.2 z hz⟩
  have hu : (39.1 : ℝ) = table.upper := congrArg Prod.fst ((unique _).mp ho)
  rw [limits.2] at hu
  norm_num at hu

/-- With the slack path fixed, the integrated shift differs on the two executions. -/
theorem unequal_constants {y : ℝ → ℝ × ℝ} (h : Admissible y table.upper) :
    (∫ t in (0 : ℝ)..step, table.matrixCost penalty (y t)
      (table.upper, slack y table.upper t)) =
      (∫ t in (0 : ℝ)..step, accel y table.upper t ^ 2 + penalty * slack y table.upper t ^ 2) -
        (∫ t in (0 : ℝ)..step, shift y t) ∧
    (∫ t in (0 : ℝ)..step, shift cruise t) < ∫ t in (0 : ℝ)..step, shift y t :=
  ⟨h.matrix_integral h.slack_continuous, push_shift_strict h⟩

/-- Across all admissible holds the global minimum is attained by one force. -/
theorem unique_effort (u : ℝ) : (∃ y, EffortOptimal y u) ↔ u = 39.1 := by
  constructor
  · rintro ⟨y, h⟩
    exact (optimal_iff.mp h).2
  · rintro rfl
    exact ⟨cruise, cruise_optimal⟩

end

end ACCCostTests
