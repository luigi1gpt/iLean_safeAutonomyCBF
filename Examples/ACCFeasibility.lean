module

public import Examples.AdaptiveCruiseControl
public import ILeanSafeAutonomyCBF.Constraints.ScalarBounds

/-! # Pointwise ACC feasibility in Section 3.3

The hard constraints are the acceleration box and one upper bound from
the distance barrier. The lower endpoint is an explicit witness whenever
the intersection is nonempty. No future availability is assumed here.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Examples.ACC

@[expose] public noncomputable section

namespace Book

/-- Speed of the lead vehicle, constant as in Example 2.1. -/
def vp : ℝ := 13.89

/-- Required distance in metres. -/
def δ : ℝ := 10

/-- Absolute acceleration limit in metres per second squared. -/
def limit : ℝ := 0.4 * 9.81

/-- Initial speed and distance. -/
def initial : ℝ × ℝ := (20, 100)

/-- Target speed for the tracking objective. -/
def desiredSpeed : ℝ := 24

/-- Reported time step in seconds. The safety theorems are continuous-time. -/
def step : ℝ := 0.1

end Book

variable (vp lo hi δ p t : ℝ) (x : ℝ × ℝ)

/-- The initial conditions use both the original gap and the first gain. -/
theorem region_iff (α : ℕ → ℝ → ℝ) :
    x ∈ (sys vp lo hi).hocbfRegion (output δ) α 2 t ↔
      0 ≤ gap δ x ∧ 0 ≤ rel vp x + α 0 (gap δ x) := by
  rw [mem_hocbfRegion_iff]
  constructor
  · intro h
    have h₁ := h 1 (by decide)
    rw [first] at h₁
    exact ⟨h 0 (by decide), h₁⟩
  · rintro ⟨h₀, h₁⟩ i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h₀
    · rw [first]
      exact h₁

theorem linear_region :
    x ∈ (sys vp lo hi).hocbfRegion (output δ) (linear p) 2 t ↔
      0 ≤ gap δ x ∧ 0 ≤ rel vp x + p * gap δ x :=
  region_iff vp lo hi δ t x (linear p)

theorem quadratic_region :
    x ∈ (sys vp lo hi).hocbfRegion (output δ) (quadratic p) 2 t ↔
      0 ≤ gap δ x ∧ 0 ≤ rel vp x + p * (gap δ x) ^ 2 :=
  region_iff vp lo hi δ t x (quadratic p)

/-- The linear row and the acceleration box select a closed interval, possibly empty. -/
theorem linear_inputs :
    (sys vp lo hi).hocbfInputs (output δ) (linear p) 2 (t, x) =
      Icc lo (min hi (linearBound vp δ p x)) :=
  inputs_sub_nonneg_Icc (linear_value vp lo hi δ p t x)

theorem linear_book_inputs :
    (sys vp lo hi).bookInputs (output δ) (linear p) 2 (t, x) =
      Icc lo (min hi (linearBound vp δ p x)) :=
  inputs_sub_nonneg_Icc (linear_book_value vp lo hi δ p t x)

/-- Exact compatibility test, including a reversed box and equality at the limit. -/
theorem linear_feasible_iff :
    ((sys vp lo hi).hocbfInputs (output δ) (linear p) 2 (t, x)).Nonempty ↔
      lo ≤ hi ∧ lo ≤ linearBound vp δ p x := by
  rw [linear_inputs, nonempty_Icc, le_min_iff]

/-- Identification with the joint feasibility predicate from Chapter 2. -/
theorem linear_joint_iff :
    IsJointlyFeasible (Icc lo hi) (fun _ : Unit ↦ Iic (linearBound vp δ p x)) ↔
      ((sys vp lo hi).hocbfInputs (output δ) (linear p) 2 (t, x)).Nonempty := by
  rw [isJointlyFeasible_Icc_upper_iff, linear_feasible_iff]
  simp

/-- The quadratic row and the acceleration box select a closed interval, possibly empty. -/
theorem quadratic_inputs :
    (sys vp lo hi).hocbfInputs (output δ) (quadratic p) 2 (t, x) =
      Icc lo (min hi (quadraticBound vp δ p x)) :=
  inputs_sub_nonneg_Icc (quadratic_value vp lo hi δ p t x)

theorem quadratic_book_inputs :
    (sys vp lo hi).bookInputs (output δ) (quadratic p) 2 (t, x) =
      Icc lo (min hi (quadraticBound vp δ p x)) :=
  inputs_sub_nonneg_Icc (quadratic_book_value vp lo hi δ p t x)

/-- Exact compatibility test, including a reversed box and equality at the limit. -/
theorem quadratic_feasible_iff :
    ((sys vp lo hi).hocbfInputs (output δ) (quadratic p) 2 (t, x)).Nonempty ↔
      lo ≤ hi ∧ lo ≤ quadraticBound vp δ p x := by
  rw [quadratic_inputs, nonempty_Icc, le_min_iff]

/-- Identification with the joint feasibility predicate from Chapter 2. -/
theorem quadratic_joint_iff :
    IsJointlyFeasible (Icc lo hi) (fun _ : Unit ↦ Iic (quadraticBound vp δ p x)) ↔
      ((sys vp lo hi).hocbfInputs (output δ) (quadratic p) 2 (t, x)).Nonempty := by
  rw [isJointlyFeasible_Icc_upper_iff, quadratic_feasible_iff]
  simp

end

end Examples.ACC
