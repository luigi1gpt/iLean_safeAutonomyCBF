module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A 20 Hz distance controller with a nonzero optimal force

A small exact example, independent of the MATLAB simulation. The model
and plant have different resistance and input gain. At speed one the
two accelerations cancel under the same force three. Distance increases
by the full box radius at each tick. No project example is imported.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven
open SafeAutonomyCBF.EventDriven.Gap SafeAutonomyCBF.SampledData

namespace IntegralDemo.UnknownACC

noncomputable section

def clock := Schedule.periodic 0 (1 / 20) (by norm_num)

def A : Gap.Model := ⟨1, by norm_num, fun v ↦ 1 / 2 + v + 3 / 2 * v ^ 2, 2, 0, 0⟩

def B (i : ℕ) : Gap.Box :=
  ⟨1, 5 + clock.tick i, 1 / 20, 1 / 20, 1 / 20, 1 / 20, 1 / 20, by norm_num⟩

def obs (t : ℝ) : Reading := ⟨1, 5 + t, 0, 0, 0⟩

def data : GapReset.Data :=
  ⟨1, by norm_num, 2, 1, 3 / 20, 0, 19 / 20, 0, fun v ↦ 1 + v + v ^ 2, A.drag⟩

/-- No mismatch at this force, even with gain 0.95. -/
theorem restart :
    data.sample 1 (0, 0) 3 = (0, 0) ∧
    GapReset.Inside (data.sample data.v (GapReset.update (0, 0)
      (data.sample data.v (0, 0) 3)) 3) (1/20) (1/20) := by
  refine ⟨?_, (data.synced_inside_iff _ _ _ _ _).mpr ?_⟩ <;>
    norm_num [data, A, GapReset.Data.sample]

theorem vertex (i : ℕ) : Minimum A (B i) (19 / 20) := by
  have h := quadratic_minimum (A := A) (B := B i) (c₀ := 1 / 2) (c₁ := 1) (c₂ := 3 / 2)
    (by norm_num) (fun _ _ ↦ by simp [A])
  convert h using 1
  norm_num [A, B, min_def, max_def]

def Q (i : ℕ) : Decision :=
  ⟨A, B i, 19 / 20, vertex i, -10, 10, by norm_num, 3, 1, 1, by norm_num, 1, by norm_num⟩

theorem period (i : ℕ) : clock.tick (i + 1) = clock.tick i + 1 / 20 := by
  simp [clock, Schedule.periodic, add_mul]

theorem optimal (i : ℕ) : (Q i).qp.IsOptimal (3, 0) := by
  have h : (0 : ℝ) ≤ clock.tick i := by
    simp only [clock, Schedule.periodic]
    positivity
  have hh : (3 : ℝ) ∈ (Q i).qp.hard := by
    rw [Decision.hard_iff, (Q i).minimum.robust_iff]
    norm_num [Q, A, B, Box.corner, Reading.gap, Gap.Model.row, Gap.Model.second,
      Gap.Model.rate]
    linarith
  refine ⟨⟨hh, by norm_num [Q, Decision.qp, B]⟩, fun z _ ↦ ?_⟩
  norm_num [PointProblem.cost, Q, Decision.qp, A]
  positivity

theorem run (T : Set ℝ) : Follows A 3 obs T := by
  constructor <;> intro t _
  · norm_num [obs, A, Gap.Model.speedDrift]
    exact (hasDerivAt_const t _).hasDerivWithinAt
  · norm_num [obs, A]
    exact ((hasDerivAt_id' t).const_add 5).hasDerivWithinAt
  · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt

/-- The sole sample of each hold is its left endpoint. The distance
variation allowance is tight at the right endpoint. -/
def guard (i : ℕ) : Guard (B i) obs (Icc (clock.tick i) (clock.tick (i + 1))) where
  samples := {clock.tick i}
  δ := 1 / 20
  measured s := (B i).signal (obs s)
  noise _ := 0
  L c := match c with
    | .distance => 1
    | _ => 0
  growth c := by cases c <;> norm_num
  cover t ht := by
    refine ⟨clock.tick i, rfl, left_mem_Icc.mpr (clock.strict i.lt_succ_self).le,
      ht.1, ?_⟩
    linarith [ht.2, period i]
  sensor _ _ _ _ := by simp
  change s _ _ t _ hst _ c := by
    cases c <;> simp [Box.signal, obs, B, abs_of_nonneg (sub_nonneg.mpr hst)]
  buffer s hs _ c := by
    obtain rfl : s = clock.tick i := hs
    cases c <;> norm_num [Box.signal, Box.radius, obs, B]

theorem execute (N : ℕ) :
    Execution clock Q (fun _ ↦ obs) (fun _ ↦ (3, 0)) (fun t ↦ 5 + t) (fun _ ↦ 1) N := by
  refine ⟨fun i _ ↦ ⟨0, rfl, by norm_num, ?_, ?_⟩, fun i _ _ ↦ optimal i,
    fun i _ _ ↦ ⟨run _, ⟨guard i⟩⟩, fun _ _ _ _ ↦ ?_⟩
  · norm_num [Q, B, A]
  · norm_num [Q, B, A]
  · norm_num [Q, B, A, Gap.Model.rate, Reading.gap, obs]

/-- 600 decisions and a fresh feasible QP at the 30-second endpoint. -/
theorem thirty_seconds :
    (∀ i ≤ 600, (Q i).qp.IsFeasible ∧ (Q i).qp.HasUniqueOptimum) ∧
    (∀ i < 600, (Q i).qp.IsOptimal (3, 0)) ∧
    ∀ t ∈ Icc (0 : ℝ) 30, 0 ≤ 5 + t ∧ 0 ≤ 1 + (5 + t) := by
  have h := (execute 600).recursive (by norm_num [clock, Schedule.periodic])
    (by norm_num [clock, Schedule.periodic])
  rw [show clock.tick 0 = 0 by simp [clock, Schedule.periodic],
    show clock.tick 600 = 30 by norm_num [clock, Schedule.periodic]] at h
  exact h

end
end IntegralDemo.UnknownACC
