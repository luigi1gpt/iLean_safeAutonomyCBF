module

import Examples.ACCSpeed
import all Tests.ACCTrajectory
import all Tests.Counterexamples.ACCSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # ACC speed checks at the book's initial state

The original continuous feedback satisfies the tightened constraints. With
maximum braking the chosen input fails the new row before the first stop,
even though another input is still pointwise feasible.
-/

open Set SafeAutonomyCBF Examples.ACC Examples.ACC.Book

namespace ACCSpeedTests

noncomputable section

section Tracking

open ACCTrajectory

/-- At rate 1/2 the residual is the constant positive lead speed divided by two. -/
theorem residual (t : ℝ) (x : ℝ × ℝ) :
    feedback (t, x) + 1 / 2 * x.1 = vp / 2 ∧ 0 < vp / 2 := by
  constructor
  · dsimp [feedback]
    ring
  · norm_num [vp]

theorem row (t : ℝ) (x : ℝ × ℝ) : SpeedRow (1 / 2) x (feedback (t, x)) := by
  rw [SpeedRow, neg_mul, neg_le_iff_add_nonneg, (residual t x).1]
  exact (residual t x).2.le

theorem invariant (a : ℝ) :
    IsForwardInvariantFrom ((sys vp (-limit) limit).closedLoop feedback) positiveSpeed a :=
  positiveSpeed_invariant vp (-limit) limit (κ := 1 / 2) (by norm_num)
    (fun t _ ↦ row t)

/-- A single control witnesses feasibility of all four inequalities. -/
theorem feasible (t : ℝ) (ht : 0 ≤ t) :
    max (-limit) (-(1 / 2) * (path t).1) ≤
      min limit (min (linearBound vp δ 1 (path t)) (quadraticBound vp δ 0.02 (path t))) :=
  (both_speed_feasible_iff vp (-limit) limit δ 1 0.02 (1 / 2) t (path t)).mp
    ⟨feedback (t, path t), ⟨linear_control t ht, quadratic_control t ht⟩, row t _⟩

/-- Reuse the comparison estimate without using the explicit speed formula. -/
theorem lower (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-t / 2) * 20 ≤ (path t).1 := by
  have h := speed_lower (T := Ici 0) (κ := 1 / 2) (by norm_num) solution
    (fun s _ ↦ row s _) ht Icc_subset_Ici_self
  rw [start, sub_zero, show -(1 / 2) * t = -t / 2 by ring] at h
  exact h

/-- Distance safety and speed positivity are certified independently. -/
theorem safe_with_speed (t : ℝ) (ht : 0 ≤ t) :
    path t ∈ positiveSpeed ∧ δ ≤ (path t).2 := by
  have h₀ : path 0 ∈ positiveSpeed := by rw [start]; norm_num [positiveSpeed, initial]
  exact ⟨positiveSpeed_from (κ := 1 / 2) (by norm_num) solution h₀
    (fun s _ ↦ row s _) t ht, (safe t ht).2.2⟩

end Tracking

section Braking

open ACCSpeedEscape

/-- The braking input stops satisfying the row a full 1/κ before the stop.
For small rates the cutoff already precedes the initial time. -/
theorem braking_row_iff {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    SpeedRow κ (path t) (feedback (t, path t)) ↔ t ≤ stop - 1 / κ := by
  rw [SpeedRow, le_sub_comm, div_le_iff₀' hκ]
  dsimp [feedback, limit, path, stop]
  constructor <;> intro h <;> nlinarith only [h]

/-- For every positive rate there is a failure inside the physical domain.
At that very point zero acceleration satisfies the entire tightened system. -/
theorem failure_before_stop {κ : ℝ} (hκ : 0 < κ) :
    ∃ t ∈ Ioo 0 stop, path t ∈ positiveSpeed ∧ DistanceTests t ∧
      ¬ SpeedRow κ (path t) (feedback (t, path t)) ∧
      (0 : ℝ) ∈ {u ∈ car.hocbfInputs (output δ) (linear 1) 2 (t, path t) ∩
        car.hocbfInputs (output δ) (quadratic 0.02) 2 (t, path t) | SpeedRow κ (path t) u} := by
  obtain ⟨t, h, ht⟩ := exists_between (max_lt (show 0 < stop by norm_num [stop])
    (sub_lt_self stop (one_div_pos.mpr hκ)))
  obtain ⟨h₀, hcut⟩ := max_lt_iff.mp h
  have hv := (speed_pos_iff t).mpr ht
  refine ⟨t, ⟨h₀, ht⟩, hv, distance_tests t h₀.le, ?_, ?_⟩
  · exact fun hr ↦ hcut.not_ge ((braking_row_iff hκ t).mp hr)
  · rw [car, both_speed_inputs]
    exact ⟨max_le (by norm_num [limit]) (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hκ.le) hv.le), le_min (by norm_num [limit]) (le_min_iff.mpr (bounds t h₀.le))⟩

/-- At the chosen rate the initial decision passes, but a check at t = 4 fails. -/
theorem initial_only :
    SpeedRow (1 / 2) (path 0) (feedback (0, path 0)) ∧ path 4 ∈ positiveSpeed ∧
    ¬ SpeedRow (1 / 2) (path 4) (feedback (4, path 4)) := by
  norm_num [SpeedRow, path, feedback, limit, positiveSpeed]

end Braking

end

end ACCSpeedTests
