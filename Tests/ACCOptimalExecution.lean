module

import Examples.ACCOptimalExecution
import all Tests.ACCQP
import all Tests.Counterexamples.ACCHold
import all Tests.Counterexamples.ACCHoldConservative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The five gain pairs on a single execution per pair

The two closed time horizons, the first decision and all later samples
refer to the same run. The QP at a nonsampling time describes the choices
available if updated there. The applied force is still held constant.
-/

open Set SafeAutonomyCBF.SampledData
open Examples.ACCResistance Examples.ACCResistance.Optimal

namespace ACCOptimalTests

noncomputable section

variable {p q : ℝ} {d : ℕ → ℝ × ℝ} {r : ℕ → ℝ → ℝ × ℝ}

theorem first (h : Run p q d r) (hg : Gains p q) : d 0 = ACCPointTests.firstDecision := by
  have ho := h.optimal 0
  rw [h.start] at ho
  exact (ACCPointTests.first_unique hg.pos hg.qpos (by linarith only [hg.pos, hg.one]) _).mp ho

def AtTime (p q : ℝ) (z : ℝ × ℝ) : Prop :=
  6 ≤ z.1 ∧ z.1 < 24 ∧ 10 ≤ z.2 ∧ 0 ≤ level p z ∧
  0 ≤ table.candidate p q z ∧ 0 ≤ table.margin p q z ∧ (qp p q z).HasUniqueOptimum

theorem at_time (h : Run p q d r) (hg : Gains p q) (t : ℝ) (ht : 0 ≤ t) :
    AtTime p q (clock.stitch r t) := by
  obtain ⟨hz, hu⟩ := h.safe hg t ht
  exact ⟨hz.slow, hz.fast, hz.distance, hz.first, hz.cap, hz.margin, hu⟩

/-- The right endpoint is itself a sample with a new optimal decision. -/
def Horizon (p q : ℝ) (d : ℕ → ℝ × ℝ) (r : ℕ → ℝ → ℝ × ℝ) (N : ℕ) (T : ℝ) : Prop :=
  clock.tick N = T ∧ (∀ t ∈ Icc 0 T, AtTime p q (clock.stitch r t)) ∧
  (∀ v, (qp p q (clock.stitch r T)).IsOptimal v ↔ v = d N) ∧
  18 * (1 / 2 : ℝ) ^ N ≤ 24 - (clock.stitch r T).1

theorem horizon (h : Run p q d r) (hg : Gains p q) {N : ℕ} {T : ℝ} (ht : clock.tick N = T) :
    Horizon p q d r N T := by
  subst T
  refine ⟨rfl, fun t ht ↦ at_time h hg t ht.1, h.decision hg N, ?_⟩
  rw [h.held.execution.stitch_eq (left_mem_Icc.mpr (clock.strict N.lt_succ_self).le)]
  exact h.error hg N

def Verified (p q : ℝ) : Prop :=
  ∃ d r, Run p q d r ∧ d 0 = ACCPointTests.firstDecision ∧
    (∀ t ≥ 0, AtTime p q (clock.stitch r t)) ∧
    Horizon p q d r 300 30 ∧ Horizon p q d r 600 60

theorem verify (hg : Gains p q) : Verified p q := by
  obtain ⟨d, r, h⟩ := exists_run hg
  refine ⟨d, r, h, first h hg, at_time h hg, horizon h hg ?_, horizon h hg ?_⟩ <;>
    norm_num [clock, Schedule.periodic, step]

theorem five_cases :
    Verified 1 1 ∧ Verified 1 2 ∧ Verified 2 2 ∧ Verified 4 4 ∧ Verified (1 / 2) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply verify <;> constructor <;> norm_num

open Counterexamples.ACCHoldConservative in
/-- Both checks reject every rate. In example 68 the next QP is empty,
whereas in example 71 it still has a unique optimum. Neither path starts
at the tabulated initial state. -/
theorem boundary_cases :
    (¬ Gains 8 8) ∧ ACCHold.path 0 ≠ initial ∧
    (qp 8 8 (ACCHold.path 0)).IsOptimal (ACCHold.force, ACCHold.slack) ∧
    (∀ d, ¬ table.HoldCheck 8 8 (ACCHold.path 0) ACCHold.force d step) ∧
    ¬ (qp 8 8 (ACCHold.path step)).IsFeasible ∧
    Gains 1 2 ∧ path 0 ≠ initial ∧ (qp 1 2 (path 0)).IsOptimal (force, slack) ∧
    (∀ d, ¬ table.HoldCheck 1 2 (path 0) force d step) ∧
    Good 1 2 (path 0) ∧ Good 1 2 (path step) ∧
    (qp 1 2 (path step)).HasUniqueOptimum := by
  obtain ⟨h₀, _, _, _, _, hn, _⟩ := ACCHold.counterexample68
  obtain ⟨hcap, h₁, _, _, hs, hold, _, hu, hr⟩ := counterexample71
  obtain ⟨hx, hc, _⟩ := hs 0 (left_mem_Icc.mpr positive.2.2.2.le)
  have hg : Gains 1 2 := by constructor <;> norm_num
  have hz : Good 1 2 (path 0) :=
    ⟨by norm_num [path, speed], by norm_num [path, speed], hx.2.1, hx.2.2, hc.ge,
      (table.program_iff 1 2 desired rate penalty positive.2.2.1.le hg.pos hg.qpos hx.1
        hcap.le).mp ⟨_, h₁.1⟩⟩
  refine ⟨?_, ?_, h₀, ACCHold.rejected, hn, hg, ?_, h₁, hr, hz, successor hg hz hold, hu⟩
  · intro h
    linarith only [h.p_le]
  · norm_num [ACCHold.path, initial]
  · norm_num [path, speed, initial]

end
end ACCOptimalTests
