module

import Examples.ACCCost
import all Tests.ACCCost
import Mathlib.Tactic.NormNum

/-! # Counterexample 81: minimizing the initial QP can increase integrated effort

Both holds are admissible on the same horizon with the same initial state,
force box, hard rows and relaxable tracking requirement. The comparison
uses pure squared acceleration, with no terminal or slack penalty.
-/

open Set MeasureTheory SafeAutonomyCBF
open Examples.ACCResistance Examples.ACCResistance.Cost ACCCostTests

namespace Counterexamples.ACCCost

noncomputable section

/-- No solution of the initial QP can give a minimum-effort first hold.
The universal statement includes every physical solution for the chosen force. -/
theorem separation (z : ℝ × ℝ) (ho : (point initial).IsOptimal z)
    {y : ℝ → ℝ × ℝ} (hi : y 0 = initial)
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ z.1) y (Icc 0 step)) :
    Admissible y z.1 ∧ IntegrableEffort y z.1 ∧
    (z.1, slack y z.1 0) = z ∧ accel y z.1 0 = 12871 / 3300 ∧
    1.51321 ≤ effort y z.1 ∧ effort cruise 39.1 < effort y z.1 ∧
    ¬ EffortOptimal y z.1 ∧
    (∫ t in (0 : ℝ)..step, shift cruise t) < ∫ t in (0 : ℝ)..step, shift y t := by
  obtain rfl := (unique z).mp ho
  have h := push_admissible hi hy
  have hlt : effort cruise 39.1 < effort y table.upper := by
    rw [cruise_cost]
    exact push_positive h
  exact ⟨h, h.integrable, first_slack h, push_initial h, push_effort h, hlt,
    fun hm ↦ hlt.not_ge (hm.2.2 cruise 39.1 cruise_admissible cruise_admissible.integrable),
    push_shift_strict h⟩

/-- Strict preference in the physical QP and the opposite strict preference
for pure acceleration effort. Both optimizers and both executions exist. -/
theorem counterexample81 :
    (∀ z, (point initial).IsOptimal z ↔ z = best) ∧ best.1 = 6474.6 ∧
    (point initial).Feasible (39.1, 3240) ∧
    (point initial).cost best < (point initial).cost (39.1, 3240) ∧
    EffortOptimal cruise 39.1 ∧ effort cruise 39.1 = 0 ∧
    (∃ y, Admissible y best.1) ∧
    ∀ z, (point initial).IsOptimal z → ∀ y : ℝ → ℝ × ℝ, y 0 = initial →
      IsSolutionOn (table.system.closedLoop fun _ ↦ z.1) y (Icc 0 step) →
      Admissible y z.1 ∧ IntegrableEffort y z.1 ∧
      1.51321 ≤ effort y z.1 ∧ effort cruise 39.1 < effort y z.1 ∧
      ¬ EffortOptimal y z.1 := by
  refine ⟨unique, by norm_num [best, limits.2], cruise_feasible, strict_point _ cruise_feasible,
    cruise_optimal, cruise_cost, push_exists, ?_⟩
  intro z ho y hi hy
  obtain ⟨h, hint, _, _, hl, hc, hn, _⟩ := separation z ho hi hy
  exact ⟨h, hint, hl, hc, hn⟩

end

end Counterexamples.ACCCost
