module

import ILeanSafeAutonomyCBF.Synthesis.HeldProjection
import all Tests.HeldSafety
import Examples.IntegralBarrier
import Mathlib.Tactic.NormNum

/-! # Project a covered execution through a switch

Reuse the mixed-order held execution with its main and auxiliary margins.
The decision is (-1/2,1/2) for one second and (0,0) thereafter. The actual
plant input is (n,z), so the second channel varies inside the first hold.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData Examples.IntegralBarrier HeldSafetyChecks

namespace HeldProjection

noncomputable section

def physical (t : ℝ) := W.R (clock.hold cmd t).1 + W.J (clock.stitch state t).2

theorem tick (n : ℕ) : clock.tick n = n := by simp [clock, Schedule.periodic]

theorem first_interval (t : ℝ) (ht : t ∈ Ico 0 1) : physical t = (-(1 / 2), t / 2) := by
  have h : t ∈ Ico (clock.tick 0) (clock.tick (0 + 1)) := by simpa [tick]
  rw [physical, clock.hold_eq cmd h, run.execution.stitch_eq (Ico_subset_Icc_self h)]
  simp [state, cmd, ramp, rate, W, div_eq_mul_inv]

/-- The same command produces different plant inputs within a single interval. -/
theorem integrated :
    clock.hold cmd 0 = clock.hold cmd (1 / 2) ∧
    physical 0 = (-(1 / 2), 0) ∧ physical (1 / 2) = (-(1 / 2), 1 / 4) := by
  rw [clock.hold_eq cmd (n := 0) (t := 0) (by norm_num [tick]),
    clock.hold_eq cmd (n := 0) (t := 1 / 2) (by norm_num [tick]),
    first_interval _ (by norm_num), first_interval _ (by norm_num)]
  norm_num

theorem safe (t : ℝ) (ht : 0 ≤ t) :
    t ∈ Ico (clock.tick (clock.index t)) (clock.tick (clock.index t + 1)) ∧
    (clock.stitch state t).1 ∈ safeSet Prod.fst ∧ physical t ∈ plant.inputs :=
  run.project_safe_on covered (by decide) (fun _ ↦ Nat.one_pos) joint t (by simpa [tick])

/-- The two closed traces agree at one, but only the new command is held. -/
theorem switch :
    clock.stitch state 1 = state 0 1 ∧ clock.stitch state 1 = state 1 1 ∧
    clock.hold cmd 1 = (0, 0) ∧ physical 1 = (0, 1 / 2) := by
  have h := run.project_at_switch 0
  norm_num [tick] at h
  refine ⟨h.1, run.execution.stitch_eq (n := 1) (by norm_num [tick]), ?_, ?_⟩
  · simpa [cmd, rate] using h.2.1
  · rw [physical, h.2.2]
    simp [W, cmd, rate, state, ramp]

/-- At the switch both projected equations hold on [1,2). -/
theorem equations_at_switch :
    IsSolutionOn (plant.closedLoop (fun p ↦ physical p.1))
      (fun s ↦ (clock.stitch state s).1) (Ico 1 2) ∧
    IsSolutionOn (W.aux.closedLoop (fun p ↦ (clock.hold cmd p.1).2))
      (fun s ↦ (clock.stitch state s).2) (Ico 1 2) := by
  have ht : (1 : ℝ) ∈ Ici (clock.tick 0) := by norm_num [tick]
  have h := run.solution_project_on covered ht
  have hu := Schedule.covers_iff_unique_active.mp covered 1 ht
  have hi : clock.index 1 = 1 := hu.unique h.1 (by norm_num [tick])
  simpa [hi, tick, physical] using h.2

end

end HeldProjection
