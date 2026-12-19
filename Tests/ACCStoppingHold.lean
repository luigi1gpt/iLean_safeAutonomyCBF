module

import Examples.ACCStoppingHold
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two repairs at the same starting point as counterexample 80

Retain the optimizer for a shorter hold, or retain the duration and use
a different legal force. Neither claim extrapolates to an infinite run.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel)
open Examples.ACCResistance Examples.ACCResistance.Stopping

namespace ACCStoppingHoldTests

noncomputable section

theorem budgets :
    budget start 4 0.05 ≤ gap table.l₀ start ∧ gap table.l₀ start < budget start 4 step ∧
    budget start 0 step ≤ gap table.l₀ start := by
  norm_num [budget, start, gap, table, step]

/-- Every full execution has a certified first half. -/
theorem half {y : ℝ → ℝ × ℝ} (hi : y 0 = start)
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ decision.1) y (Icc 0 step)) :
    ∀ t ∈ Icc 0 0.05, 0 ≤ table.stopping (y t) ∧ (qp (y t)).IsFeasible ∧
      (qp (y t)).HasUniqueOptimum := by
  have h : Icc (0 : ℝ) 0.05 ⊆ Icc 0 step := Icc_subset_Icc_right (by norm_num [step])
  refine safe_segment (hy.mono h) ?_ (by norm_num : (0 : ℝ) ≤ 4) ?_ ?_
  · intro s hs
    exact lt_of_lt_of_le (by norm_num) (push_motion hi hy s (h hs)).1
  · intro s hs
    obtain ⟨_, _, hl, hu⟩ := push_motion hi hy s (h hs)
    exact abs_le.mpr ⟨le_trans (by norm_num) hl, hu⟩
  · rw [hi, sub_zero]
    exact budgets.1

theorem short_optimal :
    (qp start).IsOptimal decision ∧
    ∃ y : ℝ → ℝ × ℝ, y 0 = start ∧
      IsSolutionOn (table.system.closedLoop fun _ ↦ decision.1) y (Icc 0 0.05) ∧
      ∀ t ∈ Icc 0 0.05, 0 ≤ table.stopping (y t) ∧ (qp (y t)).IsFeasible ∧
        (qp (y t)).HasUniqueOptimum := by
  obtain ⟨y, hi, hy⟩ := push_exists
  exact ⟨optimal, y, hi, hy.mono (Icc_subset_Icc_right (by norm_num [step])), half hi hy⟩

def compensate : ℝ := table.resistance start.1

def cruise (t : ℝ) : ℝ × ℝ := (start.1, start.2 - 0.01 * t)

theorem initial : cruise 0 = start := by simp [cruise]

theorem speed (t : ℝ) : 0 < (cruise t).1 := moving

theorem stationary (t : ℝ) : table.acceleration (cruise t).1 compensate = 0 := by
  simp [cruise, Model.acceleration, compensate]

theorem run :
    IsSolutionOn (table.system.closedLoop fun _ ↦ compensate) cruise (Icc 0 step) := by
  intro t _
  have hv := hasDerivAt_const t start.1
  have hz := ((hasDerivAt_id' t).const_mul (0.01 : ℝ)).const_sub start.2
  rw [closedLoop, table.dynamics (x := cruise t) (speed t), stationary]
  rw [show rel table.vp (cruise t) = -(0.01 * 1) by norm_num [rel, cruise, start, table]]
  exact (hv.prodMk hz).hasDerivWithinAt

/-- The same force satisfies the row continuously in this second repair. -/
theorem legal (t : ℝ) (ht : t ∈ Icc 0 step) : compensate ∈ (qp (cruise t)).hard := by
  change compensate ∈ table.system.inputs ∧
    0 ≤ table.system.cbfValue table.stopping (fun s ↦ 2 * s) (cruise t) compensate
  constructor
  · change table.lower ≤ compensate ∧ compensate ≤ table.upper
    rw [limits.1, limits.2]
    norm_num [compensate, Model.resistance, start, table, Real.sign_of_pos]
  · rw [table.stopping_value (speed t)]
    have he : (cruise t).1 = start.1 := rfl
    rw [compensate, he, add_sub_cancel_right]
    norm_num [Model.stopping, gap, rel, cruise, start, table, step] at ht ⊢
    linarith

theorem full (t : ℝ) (ht : t ∈ Icc 0 step) :
    0 ≤ table.stopping (cruise t) ∧ (qp (cruise t)).IsFeasible ∧
    (qp (cruise t)).HasUniqueOptimum := by
  refine safe_segment run (fun s _ ↦ speed s) (le_refl 0) ?_ ?_ t ht
  · intro s _
    rw [stationary, abs_zero]
  · rw [initial, sub_zero]
    exact budgets.2.2

/-- Conservative for a fixed execution with a loose acceleration bound.
The alternative is feasible but does not solve the initial optimization. -/
theorem conservative :
    (∀ δ, ¬ (qp start).IsOptimal (compensate, δ)) ∧
    gap table.l₀ start < budget start 4 step ∧
    ∀ t ∈ Icc 0 step, |table.acceleration (cruise t).1 compensate| ≤ 4 ∧
      compensate ∈ (qp (cruise t)).hard ∧ 0 ≤ table.stopping (cruise t) ∧
      (qp (cruise t)).IsFeasible := by
  refine ⟨?_, budgets.2.1, fun t ht ↦ ⟨by rw [stationary]; norm_num, legal t ht,
    (full t ht).1, (full t ht).2.1⟩⟩
  intro δ ho
  have he : compensate = table.upper := congrArg Prod.fst ((optimal_iff _).mp ho)
  rw [limits.2] at he
  norm_num [compensate, Model.resistance, start, table, Real.sign_of_pos] at he

end

end ACCStoppingHoldTests
