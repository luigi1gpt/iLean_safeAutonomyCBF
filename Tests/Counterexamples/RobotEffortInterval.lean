module

import all Tests.Counterexamples.RobotEffortFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 55. Exact thresholds for two hard rows on a straight hold

The lower speed row and the upper auxiliary force row give independent
restrictions on the constant force rate. Both include the right endpoint.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.Unicycle Examples.Robot

namespace RobotEffort

noncomputable section

/-- The expression bounded by the two lifted speed rows at state y. -/
def speedRow (y : Aug) (μ : ℝ) : ℝ := μ / mass + (2 * (y.2 / mass) + V y.1)

theorem speedRow_eq (ν t : ℝ) :
    speedRow (path ν t) ν = (2 + t + ν * (1 + 2 * t + t ^ 2 / 2)) / mass := by
  simp only [speedRow, path, V]
  ring

/-- For this single row the endpoint test suffices. At the limiting
rate the numerator factors as (1 − 10t)(62 + 21t)/241. -/
theorem speed_iff (ν : ℝ) :
    (∀ t ∈ Icc 0 step, 0 ≤ speedRow (path ν t) ν) ↔ -420 / 241 ≤ ν := by
  constructor
  · intro h
    have he := h step ⟨by norm_num [step], le_rfl⟩
    rw [speedRow_eq, step, mass] at he
    linarith
  · intro h t ht
    rw [speedRow_eq]
    apply div_nonneg _ mass_pos.le
    have he : 0 ≤ 1 - 10 * t := by linarith [show t ≤ 1 / 10 from ht.2]
    have hp : 0 ≤ 62 + 21 * t := by linarith [ht.1]
    have hc : 0 ≤ 1 + 2 * t + t ^ 2 / 2 := by linarith [ht.1, sq_nonneg t]
    linarith [mul_nonneg he hp, mul_nonneg (sub_nonneg.mpr h) hc]

/-- The upper auxiliary row bounds the sum of the current force and rate. -/
theorem force_iff (ν : ℝ) :
    (∀ t ∈ Icc 0 step, ν + (path ν t).2 ≤ forceMax) ↔ ν ≤ 49490 / 11 := by
  constructor
  · intro h
    have he := h step ⟨by norm_num [step], le_rfl⟩
    simp only [forceMax, mass, path, step] at he
    linarith
  · intro h t ht
    simp only [forceMax, mass, path]
    linarith [mul_le_mul_of_nonneg_left h ht.1, show t ≤ 1 / 10 from ht.2]

theorem optimal_row (t : ℝ) :
    speedRow (path (-2) t) (-2) = (-3 * t - t ^ 2) / mass := by
  rw [speedRow_eq]
  ring

theorem immediate_failure {t : ℝ} (ht : 0 < t) :
    speedRow (path (-2) t) (-2) < 0 := by
  rw [optimal_row]
  exact div_neg_of_neg_of_pos (by linarith [sq_nonneg t]) mass_pos

end

end RobotEffort
