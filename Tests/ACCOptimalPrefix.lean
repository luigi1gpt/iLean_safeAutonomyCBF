module

import Examples.ACCOptimalTarget
import all Tests.ACCQP
import Mathlib.Tactic.NormNum

/-! # Finite optimal prefixes without an extension hypothesis -/

open Set SafeAutonomyCBF.SampledData
open Examples.ACCResistance Examples.ACCResistance.Optimal
open ACCPointTests (firstDecision)

namespace Tests.ACCOptimalPrefix

noncomputable section

/-- A zero-length prefix places no requirements on the decisions,
including the decision at time zero. -/
theorem zero_steps (d : ℕ → ℝ × ℝ) :
    OptimalPrefix (1 / 4) 1 d (fun _ ↦ initial) 0 := by
  refine ⟨by norm_num, one_pos, by norm_num [initial], ?_, ?_, ?_⟩ <;>
    intro i hi <;> exact False.elim (Nat.not_lt_zero i hi)

/-- Outside the rectangle used for the infinite run, solve one actual
hold. Its terminal state needs no new decision. -/
theorem one_step :
    ¬ Gains (1 / 4) 1 ∧
    ∃ y : ℝ → ℝ × ℝ, y 0 = initial ∧
      ∀ d : ℕ → ℝ × ℝ, d 0 = firstDecision → OptimalPrefix (1 / 4) 1 d y 1 := by
  have hp : (0 : ℝ) < 1 / 4 := by norm_num
  have hd := ACCPointTests.first_optimal hp one_pos (by norm_num)
  have ha := accel_lt (x := initial) (by norm_num [initial]) (by norm_num [initial])
    (u := firstDecision.1) hd.1.1.1
  obtain ⟨y, h₀, hy, hv⟩ := table.hold_exists positive.2.2.2 ha (by norm_num [initial, step])
  have left : clock.tick 0 = 0 := by simp [clock, Schedule.periodic]
  have right : clock.tick 1 = step := by simp [clock, Schedule.periodic]
  refine ⟨fun hg ↦ ?_, y, h₀, fun d h ↦ ⟨hp, one_pos, ?_, ?_, ?_, ?_⟩⟩
  · have := hg.half
    norm_num at this
  · rw [h₀]
    norm_num [initial]
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    simpa only [left, Nat.zero_add, right] using hv
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    simpa only [left, Nat.zero_add, right, h] using hy
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    rw [left, h₀, h]
    exact hd

/-- The zero command after the first step is arbitrary data. Both
estimates are available for the same state trace. -/
theorem finite_bounds :
    ∃ y : ℝ → ℝ × ℝ, OptimalPrefix (1 / 4) 1
        (fun i ↦ if i = 0 then firstDecision else 0) y 1 ∧
      (∀ t ∈ Icc 0 (clock.tick 1),
        1 / Real.sqrt (1 / 324 + 40 * t) ≤ 24 - (y t).1) ∧
      9 ≤ 24 - (y (clock.tick 1)).1 := by
  obtain ⟨y, h₀, h⟩ := one_step.2
  have ho := h (fun i ↦ if i = 0 then firstDecision else 0) (by simp)
  refine ⟨y, ho, fun t ht ↦ ?_, ?_⟩
  · have hb := ho.error_time ht
    rw [h₀, show (24 - initial.1) ^ 2 = 324 by norm_num [initial]] at hb
    exact hb
  · have hb := ho.geometric 1 le_rfl
    rw [h₀, show (24 - initial.1) * (1 / 2 : ℝ) ^ 1 = 9 by norm_num [initial]] at hb
    exact hb

end
end Tests.ACCOptimalPrefix
