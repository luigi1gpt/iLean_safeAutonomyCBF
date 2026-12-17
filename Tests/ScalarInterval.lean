module

import ILeanSafeAutonomyCBF.Optimization.ScalarInterval
import Mathlib.Tactic.NormNum

/-! # Scalar interval projection: reference, weight, and residual boundaries -/

open Set SafeAutonomyCBF

namespace ScalarIntervalChecks

noncomputable section

def tracking (lo hi r w : ℝ) (hw : 0 ≤ w) : PointProblem ℝ where
  hard := Icc lo hi
  residual u := u - 2
  effort u := (u - r) ^ 2
  weight := w
  weight_nonneg := hw

/-- The soft row may be active at the projection. -/
theorem upper (z : ℝ × ℝ) :
    (tracking 1 2 4 1 zero_le_one).IsOptimal z ↔ z = (2, 0) := by
  rw [PointProblem.isOptimal_iff_project_Icc (lo := 1) (hi := 2) (r := 4)
    rfl zero_lt_one (fun _ _ ↦ rfl) (by norm_num [tracking])]
  norm_num

theorem interior (z : ℝ × ℝ) :
    (tracking 0 3 1 1 zero_le_one).IsOptimal z ↔ z = (1, 0) := by
  rw [PointProblem.isOptimal_iff_project_Icc (lo := 0) (hi := 3) (r := 1)
    rfl zero_lt_one (fun _ _ ↦ rfl) (by norm_num [tracking])]
  norm_num

theorem reversed (z : ℝ × ℝ) : ¬ (tracking 2 1 0 1 zero_le_one).IsOptimal z := by
  rw [PointProblem.isOptimal_iff_project_Icc (lo := 2) (hi := 1) (r := 0)
    rfl zero_lt_one (fun _ _ ↦ rfl) (by norm_num [tracking])]
  norm_num

/-- At zero weight a second slack has the very same optimal cost. -/
theorem free_slack :
    let Q := tracking 1 2 0 0 le_rfl
    Q.IsOptimal (1, 0) ∧ Q.IsOptimal (1, 1) := by
  let Q := tracking 1 2 0 0 le_rfl
  have h : Q.IsOptimal (1, 0) := by
    have hp := PointProblem.isOptimal_project_Icc (Q := Q)
      (lo := 1) (hi := 2) (r := 0) rfl (by norm_num) (fun _ _ ↦ rfl)
      (by norm_num [Q, tracking])
    simpa using hp
  exact ⟨h, ⟨h.1.1, h.1.2.trans zero_le_one⟩, fun z hz ↦ by
    simpa [PointProblem.cost, Q, tracking] using h.2 z hz⟩

end
end ScalarIntervalChecks
