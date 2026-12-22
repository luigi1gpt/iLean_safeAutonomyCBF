module

import ILeanSafeAutonomyCBF
import all Tests.Counterexamples.StateLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Regression tests for the one-call criterion

Use the same isolated row, controller, physical OCP and clock as in
counterexamples 89 and 103. Only the comparison domain varies.
-/

open Set SafeAutonomyCBF.Learning StateLabelsCounterexample

namespace RegularDepthTests

noncomputable section

def high : Set ℝ := Icc (4 / 3) 2
def low : Set ℝ := Icc (1 / 2) (3 / 4)

theorem high_success {x : ℝ} (hx : x ∈ high) :
    (controlProblem x).IsFeasible ∧ O.HasQPPath () 2 x := by
  have hd : x ∈ D := ⟨le_trans (by norm_num : (1 : ℝ) / 2 ≤ 4 / 3) hx.1, hx.2⟩
  exact ⟨feasible_on hd, (two hd).mpr hx.1⟩

/-- The left endpoint itself supplies the full witness, at equality. -/
theorem high_reliable : O.LabelDepth () () high 1 ∧ O.OneStepReliable () () high := by
  have h₀ : (4 : ℝ) / 3 ∈ high := by norm_num [high]
  have hr : O.IsRegularObstacle () () high :=
    ⟨⟨_, h₀⟩, show 0 < 2 by decide, fun _ hx _ hy ↦
      iff_of_true (high_success hx).2 (high_success hy).2⟩
  have hp := (high_success h₀).2
  have ho := hp.one (by decide)
  exact ⟨Online.labelDepth_one_iff.mpr hr, (hr.oneStepReliable_iff_of_one h₀ ho).mpr hp⟩

theorem low_failure {x : ℝ} (hx : x ∈ low) :
    (controlProblem x).IsFeasible ∧ ¬ O.HasQPPath () 1 x ∧ ¬ O.HasQPPath () 2 x := by
  obtain ⟨ho, ht⟩ := constant_failure.2 x hx
  exact ⟨ho, fun hp ↦ (show x < 1 from lt_of_le_of_lt hx.2 (by norm_num)).not_ge
    ((first x).mp hp), ht⟩

/-- The second branch is needed even on a nonempty physical domain. -/
theorem low_reliable : O.LabelDepth () () low 1 ∧ O.OneStepReliable () () low ∧
    ¬ ∃ x ∈ low, (O.isolated ()).HasQPPath () O.steps x := by
  have hr : O.IsRegularObstacle () () low := constant_failure.1
  exact ⟨Online.labelDepth_one_iff.mpr hr,
    hr.oneStepReliable_iff.mpr (.inr fun _ hx ↦ (low_failure hx).2.1),
    fun ⟨_, hx, hp⟩ ↦ (low_failure hx).2.2 hp⟩

/-- With the first QP infeasible, the preterminal obligations of P1-01
are vacuous. The longer test has a genuine negative record. -/
theorem low_record {x : ℝ} (hx : x ∈ low) :
    ∃ r, O.QPLabel () 2 x r (-1) := by
  have hf : ¬ (O.problem () (O.τ.tick 0, x)).IsFeasible :=
    fun hp ↦ (low_failure hx).2.1 (Online.hasQPPath_one_iff.mpr hp)
  have stop (r : Trial ℝ ℝ) (hr : O.Follows () none x Online.anyInput r 0) :
      ¬ (O.feedbackProblem () none (O.τ.tick 0, r.x (O.τ.tick 0))).IsFeasible := by
    rw [hr.start]
    exact hf
  have ha : O.CanAdvance () 2 none x Online.anyInput := by
    intro i hi r hr _ _ h
    obtain rfl : i = 0 := by omega
    exact (stop r hr h).elim
  have hu : O.UniqueReplayInputs () 2 none x Online.anyInput := by
    intro i hi r hr _ z _ h
    obtain rfl : i = 0 := by omega
    exact (stop r hr ⟨z, h.1⟩).elim
  exact (low_reliable.2.1.negative_iff hx (show 0 < 2 by decide) ha hu).mpr hf

/-- Exact false-positive band in the original comparison domain. -/
theorem false_positive_iff {x : ℝ} (hx : x ∈ D) :
    (O.HasQPPath () 1 x ∧ ¬ O.HasQPPath () 2 x) ↔ x ∈ Ico 1 (4 / 3) := by
  rw [first, two hx, not_le, mem_Ico]

/-- Outside the regular branch even a full witness need not suffice. -/
theorem irregular_witness : O.IsIrregularObstacle () () D ∧
    (∃ x ∈ D, (O.isolated ()).HasQPPath () O.steps x) ∧ ¬ O.OneStepReliable () () D := by
  have h : (1 : ℝ) ∈ D := by norm_num [D]
  have he := (false_positive_iff h).mpr (by norm_num)
  exact ⟨irregular, ⟨2, by norm_num [D], (high_success (x := 2) (by norm_num [high])).2⟩,
    fun hr ↦ he.2 ((hr _ h).mp he.1)⟩

/-- An empty domain gives vacuous agreement but cannot justify sampling.
An empty window is excluded even when the domain is nonempty. -/
theorem empty_boundaries :
    O.OneStepReliable () () ∅ ∧ ¬ O.LabelDepth () () ∅ 1 ∧
    ¬ ({ O with steps := 0 } : Online Unit ℝ ℝ Unit).LabelDepth () () high 1 := by
  rw [Online.labelDepth_one_iff, Online.labelDepth_one_iff]
  exact ⟨fun _ hx ↦ (notMem_empty _ hx).elim,
    fun hr ↦ not_nonempty_empty hr.1, fun hr ↦ (lt_irrefl 0) hr.2.1⟩

theorem depth_one :
    ({ O with steps := 1 } : Online Unit ℝ ℝ Unit).OneStepReliable () () D :=
  fun _ _ ↦ Iff.rfl

end
end RegularDepthTests
