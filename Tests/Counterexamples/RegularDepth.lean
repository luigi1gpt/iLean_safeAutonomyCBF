module

import ILeanSafeAutonomyCBF.Learning.RegularDepth
import all Tests.Counterexamples.StateLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 103. Every one-step label can be a false positive

Restrict counterexample 89 to [1, 5/4]. The obstacle is regular because
every two-call test fails, although all starts admit a physical half-second
plan and the first point problem is always feasible. Every optimal hold
has the same endpoint, so changing the tie-break cannot fix the depth.
-/

open Set SafeAutonomyCBF.Learning
open StateLabelsCounterexample (O controlProblem feasible_on first two prefix_run run point row)

namespace RegularDepthCounterexample

noncomputable section

def D : Set ℝ := Icc 1 (5 / 4)

theorem subset : D ⊆ StateLabelsCounterexample.D :=
  fun _ hx ↦ ⟨le_trans (by norm_num : (1 : ℝ) / 2 ≤ 1) hx.1,
    hx.2.trans (by norm_num : (5 : ℝ) / 4 ≤ 2)⟩

variable {x : ℝ}

theorem physical (hx : x ∈ D) : (controlProblem x).IsFeasible :=
  feasible_on (subset hx)

theorem one (hx : x ∈ D) : O.HasQPPath () 1 x :=
  (first x).mpr hx.1

theorem no_two (hx : x ∈ D) : ¬ O.HasQPPath () 2 x := by
  rw [two (subset hx)]
  exact not_le.mpr (lt_of_le_of_lt hx.2 (by norm_num))

/-- The best hard residual after any real optimal first hold is attained
at input 1 and is at most -1/16, including the upper endpoint. -/
theorem best_residual (hx : x ∈ D) {r : Trial ℝ ℝ} (hp : O.ReplaysTo () x r 1) :
    let y := (O.τ.tick 1, r.x (O.τ.tick 1))
    IsGreatest (O.value () () y '' O.S.inputs) (3 * x / 4 - 1) ∧ 3 * x / 4 - 1 ≤ -1 / 16 := by
  dsimp only
  rw [StateLabelsCounterexample.next hp (subset hx).2]
  refine ⟨⟨⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩, by linarith [hx.2]⟩
  · rw [row]
    linarith
  · rintro _ ⟨u, hu, rfl⟩
    rw [row]
    linarith [show u ≤ 1 from hu.2]

theorem all_fail (hx : x ∈ D) {r : Trial ℝ ℝ} (hp : O.ReplaysTo () x r 1) :
    ¬ (O.problem () (O.τ.tick 1, r.x (O.τ.tick 1))).IsFeasible := by
  rw [point, StateLabelsCounterexample.next hp (subset hx).2]
  linarith [hx.2]

/-- One and the same trial supplies the short positive verdict and the
long negative verdict. It contains an actual optimal first hold. -/
theorem records (hx : x ∈ D) :
    O.ReplaysTo () x (run x) 1 ∧ O.QPLabel () 1 x (run x) 1 ∧
    O.QPLabel () 2 x (run x) (-1) := by
  have hp := prefix_run hx.1 (subset hx).2
  exact ⟨hp, ⟨0, by decide, ⟨hp.start, by simp, by simp⟩,
    .inl ⟨rfl, rfl, _, (hp.optimal 0 (by decide)).1⟩⟩,
    1, by decide, hp, .inr ⟨rfl, all_fail hx hp⟩⟩

theorem calls (hx : x ∈ D) :
    O.feedbackLabel () 1 none x 1 1 ∧ O.feedbackLabel () 2 none x (-1) 2 := by
  have hp := (records hx).1
  exact ⟨Online.feedbackLabel_one_iff.mpr
    ⟨rfl, .inl ⟨rfl, (point _ _).mpr hx.1⟩⟩,
    1, by decide, rfl, _, hp.start, hp.optimal, hp.ode, .inr ⟨rfl, all_fail hx hp⟩⟩

theorem regular : O.IsRegularObstacle () () D :=
  ⟨⟨1, by norm_num [D]⟩, show 0 < 2 by decide,
    fun _ hx _ hy ↦ iff_of_false (no_two hx) (no_two hy)⟩

theorem prescribed : O.LabelDepth () () D 1 := .inl ⟨regular, rfl⟩

/-- The prescribed one-call label accepts every physically feasible start
in this interval, but none has a two-call path. -/
theorem all_false_positives :
    O.IsRegularObstacle () () D ∧ O.LabelDepth () () D 1 ∧
      ∀ x ∈ D, (controlProblem x).IsFeasible ∧
        (O.isolated ()).HasQPPath () 1 x ∧ ¬ (O.isolated ()).HasQPPath () O.steps x :=
  ⟨regular, prescribed, fun _ hx ↦ ⟨physical hx, one hx, no_two hx⟩⟩

/-- Instantiate the failure criterion on a nonempty physical domain. -/
theorem not_reliable : ¬ O.OneStepReliable () () D := by
  obtain ⟨x, hx⟩ := regular.1
  exact regular.not_oneStepReliable_iff.mpr ⟨⟨x, hx, one hx⟩, fun _ hy ↦ no_two hy⟩

end
end RegularDepthCounterexample
