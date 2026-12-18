module

import all Tests.ACCQP
import Examples.ACCHoldExistence
import Examples.ACCInterval
import Examples.ACCTable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # First zero-order hold for all gain pairs in Figs. 4.5–4.8

We certify an actual 0.1 s solution starting at the tabulated state, using
the unique optimizer. The subsequent point problems have unique optima.
This test makes no assumption about existence on a longer time interval.
-/

open Set SafeAutonomyCBF
open Examples.ACC (gap rel)
open Examples.ACCResistance

namespace ACCPointTests

noncomputable section

variable {p q : ℝ}

theorem reserve (hp : 0 < p) (hq : 0 < q) (hs : 1 ≤ p + q) :
    table.HoldCheck p q initial firstDecision.1 4 step := by
  refine ⟨(first_hard hp hq hs).1, ?_, ?_, ?_, ?_⟩
  · norm_num [table, initial, firstDecision, Model.acceleration, Model.resistance,
      Real.sign_of_pos]
  · norm_num [initial, step]
  · norm_num [table, firstDecision, Model.distanceFloor, initial, step, Model.resistance,
      Real.sign_of_pos, max_def]
    linarith only [hs, mul_pos hp hq]
  · norm_num [table, firstDecision, initial, step, Model.resistance, Real.sign_of_pos]
    linarith only [ratio_pos hp hq]

/-- The reserve is valid at the actual first maximizer of propulsion.
The successor at the right endpoint is included. -/
theorem first_hold (hp : 0 < p) (hq : 0 < q) (hs : 1 ≤ p + q) :
    (qp p q initial).IsOptimal firstDecision ∧
    ∃ y, y 0 = initial ∧
      IsSolutionOn (table.system.closedLoop fun _ ↦ firstDecision.1) y (Icc 0 step) ∧
      ∀ t ∈ Icc 0 step, y t ∈ table.sampleDomain p ∧ 0 ≤ table.candidate p q (y t) ∧
        table.Hard p q (y t) firstDecision.1 ∧ (qp p q (y t)).HasUniqueOptimum := by
  have hr := reserve hp hq hs
  have hi : initial ∈ table.sampleDomain p := by
    simp only [Model.sampleDomain, mem_ofPred_eq, gap, rel, initial, table]
    refine ⟨by norm_num, by norm_num, ?_⟩
    linarith
  have hc : 0 ≤ table.candidate p q initial := by
    norm_num [Model.candidate, table, initial, rel]
    linarith only [ratio_pos hp hq]
  obtain ⟨y, hy, hsol, _⟩ := table.hold_exists positive.2.2.2 hr.rate hr.moving
  refine ⟨first_optimal hp hq hs, y, hy, hsol, ?_⟩
  rw [← hy] at hr hi hc
  have hstep : table.HoldCheck p q (y 0) firstDecision.1 4 (step - 0) := by rwa [sub_zero]
  intro t ht
  obtain ⟨hx, hcap, hf⟩ := table.safe_hold p q desired rate penalty positive.2.2.1.le hp hq
    le_rfl hsol hstep hi hc t ht
  exact ⟨hx, hcap, (table.hard_on_hold p q hp hq hsol hstep t ht).2,
    (table.unique_iff p q desired rate penalty positive.2.2.1.le _ hp hq).mpr
      ⟨positive.2.2.1, hf⟩⟩

/-- At the table state, for all possible optimal force selections, the
corrected problem passes Definition 4.1. This is a one-step domain. -/
theorem first_step (hp : 0 < p) (hq : 0 < q) (hs : 1 ≤ p + q) :
    IsFeasibilityConstraintOn {initial} (fun x ↦ (qp p q x).IsFeasible)
      (table.holdStep (fun x u ↦ ∃ δ, (qp p q x).IsOptimal (u, δ)) step)
      (table.candidate p q) := by
  have h := first_hold hp hq hs
  refine table.recursive_of_selection p q desired rate penalty positive.2.2.1.le hp hq
    positive.2.2.2 ?_ ?_
  · obtain ⟨y, hy, _, hsafe⟩ := h.2
    exact singleton_subset_iff.mpr (hy ▸ (hsafe 0 (left_mem_Icc.mpr positive.2.2.2.le)).1)
  · rintro _ rfl _ _
    refine ⟨⟨_, _, h.1⟩, ?_⟩
    rintro u ⟨δ, ho⟩
    have he : u = firstDecision.1 := congrArg Prod.fst ((first_unique hp hq hs _).mp ho)
    exact ⟨4, he.symm ▸ reserve hp hq hs⟩

end
end ACCPointTests
