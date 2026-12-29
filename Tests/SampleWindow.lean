module

import ILeanSafeAutonomyCBF.EventDriven.SampleWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Two authorizing checks, one alarm and a delayed response

The signal is t, the measured value is t - 1/4, and the switch occurs at
5/2. The last half unit of time is still covered by the sample at 1. -/

open Set SafeAutonomyCBF.SampledData SafeAutonomyCBF.EventDriven

namespace SampleWindowTests

noncomputable section

def clock : Schedule := ⟨fun i ↦ (i : ℝ), Nat.strictMono_cast⟩

def measured (t : ℝ) : ℝ := t - 1 / 4

theorem gap (i : ℕ) (_ : i ≤ 1) : clock.tick (i + 1) - clock.tick i ≤ 1 := by
  simp [clock]

theorem response : 5 / 2 - clock.tick (1 + 1) ∈ Icc (0 : ℝ) (1 / 2) := by
  norm_num [clock, mem_Icc]

theorem reading (i : ℕ) (_ : i ≤ 1) : |id (clock.tick i) - measured (clock.tick i)| ≤ 1 / 4 := by
  norm_num [measured]

theorem growth : LipschitzOnWith 1 (id : ℝ → ℝ) (Icc (clock.tick 0) (5 / 2)) :=
  LipschitzWith.id.lipschitzOnWith

def guard := SampleGuard.of_schedule clock 1 measured (by norm_num) (by norm_num)
  gap response reading growth

theorem accepted : guard.Strict 3 := by
  apply SampleGuard.strict_of_schedule
  intro i hi
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;>
    norm_num [earlyThreshold, measured, clock, abs_of_neg, abs_of_pos]

/-- The alarm itself is not required to pass the continuation test. -/
theorem alarm :
    clock.tick 0 ∈ guard.samples ∧
    earlyThreshold 3 guard.d guard.L 1 (1 / 2) < |measured (clock.tick 2)| ∧
    ∀ t ∈ Icc (0 : ℝ) (5 / 2), |t| < 3 := by
  refine ⟨guard.fresh (by norm_num [clock]), ?_, fun t ht ↦ accepted.inside ?_⟩
  · norm_num [earlyThreshold, guard, SampleGuard.of_schedule, measured, clock, abs_of_pos]
  · simpa [clock] using ht

theorem closed : guard.Closed (5 / 2) := by
  rintro _ ⟨i, hi, rfl⟩ _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (mem_Iic.mp hi) with rfl | rfl <;>
    norm_num [guard, SampleGuard.of_schedule, measured, clock, earlyThreshold,
      abs_of_neg, abs_of_pos]

theorem boundary :
    ¬guard.Strict (5 / 2) ∧
    (∀ t ∈ Icc (0 : ℝ) (5 / 2), |t| ≤ 5 / 2) ∧
    (∀ t ∈ Ico (0 : ℝ) (5 / 2), |t| < 5 / 2) ∧
    |id (5 / 2 : ℝ)| = 5 / 2 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro ho
    have h := ho.inside (t := 5 / 2) (by norm_num [clock, mem_Icc])
    norm_num at h
  · intro t ht
    exact closed.within (t := t) (by simpa [clock] using ht)
  · intro t ht
    have ht' : t ∈ Icc (clock.tick 0) (5 / 2) := by
      simpa [clock] using (show t ∈ Icc (0 : ℝ) (5 / 2) from ⟨ht.1, ht.2.le⟩)
    have pos : 0 < guard.L := by norm_num [guard, SampleGuard.of_schedule]
    rcases le_total t 1 with h | h
    · exact closed.inside_of_recent (s := 0) (t := t) pos
        ⟨0, Nat.zero_le _, by simp [clock]⟩ (by norm_num [clock, mem_Icc]) ht' ht.1
        (by linarith)
    · exact closed.inside_of_recent (s := 1) (t := t) pos
        ⟨1, mem_Iic.mpr le_rfl, by simp [clock]⟩ (by norm_num [clock, mem_Icc]) ht' h
        (by linarith [ht.2])

/-- Omitting any one of the three allowances would pass the reading at 1,
even though the actual signal is outside the smaller radius at the switch. -/
theorem missing_allowance :
    |measured 1| < earlyThreshold (19 / 8) 0 1 1 (1 / 2) ∧
    |measured 1| < earlyThreshold (19 / 8) (1 / 4) 1 0 (1 / 2) ∧
    |measured 1| < earlyThreshold (19 / 8) (1 / 4) 1 1 0 ∧
    earlyThreshold (19 / 8) (1 / 4) 1 1 (1 / 2) < |measured 1| ∧
    19 / 8 < |id (5 / 2 : ℝ)| := by
  norm_num [earlyThreshold, measured, abs_of_pos]

theorem exhausted :
    ¬∃ z : ℝ, |z| < earlyThreshold (7 / 4) (1 / 4) 1 1 (1 / 2) := by
  rw [exists_lt_earlyThreshold_iff]
  norm_num

theorem two_sensors :
    |((1 : ℝ) - 0) - (7 / 8 - 1 / 8)| ≤ 1 / 8 + 1 / 8 :=
  difference_noise (by norm_num [abs_of_pos]) (by norm_num [abs_of_neg])

/-- Zero growth and zero noise allow a strict test for any response time,
but a reading on the boundary gives no strict margin even at age zero. -/
theorem constant_signal (τ : ℝ) (hτ : 0 ≤ τ) :
    (∀ z w : ℝ, |z - 1| ≤ 0 → |w - z| ≤ 0 * (1 + τ) → |w| < 2) ∧
    |(1 : ℝ)| ≤ earlyThreshold 1 0 0 1 τ ∧ ¬ |(1 : ℝ)| < earlyThreshold 1 0 0 1 τ := by
  refine ⟨(earlyThreshold_robust_iff (by norm_num) (by norm_num) (by norm_num) hτ).mp ?_, ?_⟩ <;>
    norm_num [earlyThreshold]

end

end SampleWindowTests
