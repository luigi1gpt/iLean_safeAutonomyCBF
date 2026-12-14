module

import ILeanSafeAutonomyCBF

/-! # Two feasible affine rows need not have a common input (Section 2.5.2) -/

open Set SafeAutonomyCBF

namespace JointFeasibilityCounterexample

noncomputable section

def allowed : Set ℝ := Icc (-1) 1

/-- The lower bound 1 ≤ u is written as -u ≤ -1. The other row is u ≤ 0. -/
def rows : Bool → AffineConstraint ℝ
  | false => ⟨-(ContinuousLinearMap.id ℝ ℝ), -1⟩
  | true  => ⟨ContinuousLinearMap.id ℝ ℝ, 0⟩

theorem lower (u : ℝ) : u ∈ (rows false).inputs ↔ 1 ≤ u := by
  change -u ≤ -1 ↔ 1 ≤ u
  exact neg_le_neg_iff

theorem upper (u : ℝ) : u ∈ (rows true).inputs ↔ u ≤ 0 := Iff.rfl

/-- On the same nonempty interval, 1 satisfies the first row and 0 the second.
Any common witness would imply 1 ≤ 0. -/
theorem separate_not_joint :
    IsIndividuallyFeasible allowed (fun i ↦ (rows i).inputs) ∧
    ¬ IsJointlyFeasible allowed (fun i ↦ (rows i).inputs) := by
  constructor
  · intro i
    cases i with
    | false => exact ⟨1, by simp [allowed], (lower 1).mpr le_rfl⟩
    | true => exact ⟨0, by simp [allowed], (upper 0).mpr le_rfl⟩
  · intro h
    obtain ⟨u, _, hall⟩ := isJointlyFeasible_iff.mp h
    have impossible : (1 : ℝ) ≤ 0 := ((lower u).mp (hall false)).trans ((upper u).mp (hall true))
    exact (not_le.mpr zero_lt_one) impossible

/-- The converse fails even for two affine constraints on a fixed closed interval. -/
theorem not_converse :
    ¬ ∀ A : Bool → AffineConstraint ℝ,
      IsIndividuallyFeasible allowed (fun i ↦ (A i).inputs) →
        IsJointlyFeasible allowed (fun i ↦ (A i).inputs) :=
  fun h ↦ separate_not_joint.2 (h rows separate_not_joint.1)

end

end JointFeasibilityCounterexample
