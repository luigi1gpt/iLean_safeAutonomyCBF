module

import all Tests.DriftClock
import all Tests.DriftOptimum
import ILeanSafeAutonomyCBF.EventDriven.DriftHistory
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Counterexample 160. Repeated historical drift correction

The plant is exact in its safety coordinate. The unique optimal physical
command is one before and after each update. At time two the post-reset
rate is on a face. The last search uses the literal strictly-later equality
in (7.18), without claiming a strictly interior restart at time two.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open SafeAutonomyCBF.EventDriven.DriftHistory DriftPlant DriftOptimum

namespace Counterexamples.DriftReplay

noncomputable section

/-- Only indices 0 through 3 are used. Index zero is the initial condition. -/
def time : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ + 3 => 4

def value : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | _ + 3 => 6

/-- Evaluate the innovation on the actual pre-reset model, not its successor. -/
def sample : ℕ → E
  | 0 => 0
  | k + 1 => errorRate plant (model (value k)) (x (time (k + 1)))
      (y (time k) (value k) (time (k + 1))) 1

theorem readings : sample 0 = 0 ∧ sample 1 = vec 1 0 ∧
    sample 2 = vec 1 0 ∧ sample 3 = vec 1 0 := by
  norm_num [sample, time, value, rate_eq]

theorem corrections : driftSum sample 1 = vec 1 0 ∧ driftSum sample 2 = vec 2 0 ∧
    driftSum sample 3 = vec 3 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := readings
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    norm_num [driftSum, Finset.sum_range_succ, h0, h1, h2, h3]

/-- The four proposed drift values solve the literal recurrence, including
the zero padding. Nothing is assumed about the drift after the third reset. -/
theorem values (k : ℕ) (hk : k ≤ 3) :
    (model (value k)).f = fun _ ↦ cumulative (0 : E) sample k := by
  obtain ⟨h1, h2, h3⟩ := corrections
  have cases4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases4 with rfl | rfl | rfl | rfl <;> funext z <;> ext i <;> fin_cases i <;>
    norm_num [model, value, cumulative, h1, h2, h3]

theorem reset_at (k : ℕ) (hk : k < 3) :
    IsModelReset (model (value k)) (model (value (k+1))) (x (time (k+1)))
      (y (time k) (value k) (time (k+1))) (x (time (k+1))) (driftSum sample (k+1)) :=
  cumulative_reset (b := 0) (by rw [values k hk.le]) (by rw [values (k+1) hk])

theorem contact (k : ℕ) (hk : k < 3) :
    FirstAfter (mon (time k) (value k)).Hit (time k) (time (k+1)) := by
  have cases3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases3 with rfl | rfl | rfl
  · exact DriftClock.first_three.1
  · exact DriftClock.first_three.2.1
  · exact DriftClock.first_three.2.2

theorem sample_deriv (k : ℕ) (hk : k < 3) :
    derivWithin (stateError x (y (time k) (value k))) (Icc (time k) (time (k+1)))
      (time (k+1)) = sample (k+1) := by
  have ht := (contact k hk).1
  rw [error_deriv ht (right_mem_Icc.mpr ht.le), sample, rate_eq]

/-- Check execution and all three event searches on the same clock. -/
theorem segment (k : ℕ) (hk : k < 3) :
    IsJointRunOn plant (model (value k)) (fun _ ↦ 1) x (y (time k) (value k))
      (Icc (time k) (time (k+1))) ∧
    FirstAfter (mon (time k) (value k)).Hit (time k) (time (k+1)) ∧
    (∀ t ∈ Icc (time k) (time (k+1)), (mon (time k) (value k)).Within t) ∧
    IsModelReset (model (value k)) (model (value (k+1))) (x (time (k+1)))
      (y (time k) (value k) (time (k+1))) (x (time (k+1))) (driftSum sample (k+1)) := by
  refine ⟨run _ _ _, contact k hk, ?_, reset_at k hk⟩
  intro t ht
  by_cases h : k = 2
  · subst k
    exact DriftClock.third_closed ht
  have ha : value k = time k := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rfl
  have hi : (mon (time k) (value k)).Inside (time k) := ha.symm ▸ DriftClock.restart _
  exact Monitor.within_of_no_earlier (regular _ _ _) hi (contact k hk).2.2 ht

/-- Even the final frozen decision exists and has physical command one.
Its algebraic feasibility does not repair the failed restart. -/
theorem decisions (k : ℕ) :
    let t := time k
    let a := value k
    Exact (C t) (model a) id (Q t a).dir (Q t a).R ∧
    (Q t a).point.IsOptimal (fun _ ↦ 1, slack t a) ∧
    ∀ z, (Q t a).point.IsOptimal z → command (Q t a).dir z.1 = 1 := by
  have hp : 0 ≤ time k ∧ time k ≤ 20 ∧ 0 ≤ value k := by
    match k with
    | 0 | 1 | 2 | _ + 3 => norm_num [time, value]
  exact ⟨(exact_iff hp.1 _).mpr hp.2.1, optimal hp.1 hp.2.2,
    fun _ ↦ command_eq_one hp.1 hp.2.2⟩

/-- No change in command or gain can account for the failure. -/
theorem post_rate (k : ℕ) (hk : k < 3) :
    (mon (time (k+1)) (value (k+1))).de (time (k+1)) 0 =
      -c 0 (∑ i ∈ Finset.range (k+1), sample i) := by
  have h := (reset_at k hk).residual_sum plant 1 1 (show sample (k+1) = _ from rfl)
  simp only [resetMismatch, gain, sub_self, zero_sub] at h
  change c 0 (errorRate plant _ _ (y _ _ _) 1) = _
  rw [sync, errorRate, h, map_neg]

theorem first_failure :
    (mon 0 0).Inside 0 ∧ (mon 1 1).Inside 1 ∧
    (mon 2 3).Within 2 ∧ ¬ (mon 2 3).Inside 2 :=
  ⟨DriftClock.restart _, DriftClock.restart _, DriftClock.boundary⟩

/-- Two valid strict starts, then loss of strictness and finally a violation
of the closed box if the positive-delay search is continued. -/
theorem counterexample160 :
    x 0 = 0 ∧ (∀ t, 0 ≤ t → 0 ≤ c 1 (x t)) ∧
    sample 0 = 0 ∧
    (∀ k, k < 3 →
      IsJointRunOn plant (model (value k)) (fun _ ↦ 1) x (y (time k) (value k))
        (Icc (time k) (time (k+1))) ∧
      FirstAfter (mon (time k) (value k)).Hit (time k) (time (k+1)) ∧
      (∀ t ∈ Icc (time k) (time (k+1)), (mon (time k) (value k)).Within t) ∧
      IsModelReset (model (value k)) (model (value (k+1))) (x (time (k+1)))
        (y (time k) (value k) (time (k+1))) (x (time (k+1))) (driftSum sample (k+1))) ∧
    (∀ k, k ≤ 3 →
      (Q (time k) (value k)).point.IsOptimal (fun _ ↦ 1, slack (time k) (value k)) ∧
      ∀ z, (Q (time k) (value k)).point.IsOptimal z →
        command (Q (time k) (value k)).dir z.1 = 1) ∧
    (mon 1 1).de 1 0 = 0 ∧ (mon 2 3).de 2 0 = -1 ∧ (mon 4 6).de 4 0 = -2 ∧
    (mon 0 0).Inside 0 ∧ (mon 1 1).Inside 1 ∧
    (mon 2 3).Within 2 ∧ ¬ (mon 2 3).Inside 2 ∧
    (∀ t ∈ Ioo (2 : ℝ) 4, (mon 2 3).Inside t) ∧ ¬ (mon 4 6).Within 4 := by
  refine ⟨x_initial, fun _ ↦ safe, readings.1, segment,
    fun k _ ↦ (decisions k).2, ?_, ?_, ?_, first_failure.1, first_failure.2.1,
    DriftClock.boundary.1, DriftClock.boundary.2, fun _ ↦ DriftClock.reentry, DriftClock.outside⟩
  all_goals norm_num [de0]

end

end Counterexamples.DriftReplay
