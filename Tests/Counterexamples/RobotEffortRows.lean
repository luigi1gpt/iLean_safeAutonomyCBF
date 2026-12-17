module

import all Tests.Counterexamples.RobotEffortFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 55. Physical bounds and the hard rows along a straight hold

Every initially feasible rate lies between −2 and 4949. On paths in this
range we can check the physical limits without assuming segment feasibility.
A second rate μ can be tested at the current state, without changing the path.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.Unicycle Examples.Robot

namespace RobotEffort

noncomputable section

/-- Bounds from the trajectory, independent of all QP certificates. -/
structure Bounds (y : Aug) : Prop where
  force : y.2 ∈ Icc (4 / 5) 496
  speed : V y.1 ∈ Icc 0 (1 / 50)
  clear : 29 ≤ margin radiusBound y.1
  radial : N y.1 = -1
  straight : yaw y.1 = 0

theorem bounds {ν t : ℝ} (hν : ν ∈ Icc (-2 : ℝ) 4949) (ht : t ∈ Icc 0 step) :
    Bounds (path ν t) := by
  have h₀ := ht.1
  have h₁ : t ≤ 1 / 10 := ht.2
  have h₂ : t ^ 2 ≤ 1 / 100 := (pow_le_pow_left₀ h₀ h₁ 2).trans (by norm_num)
  have h₃ : t ^ 3 ≤ 1 / 1000 := (pow_le_pow_left₀ h₀ h₁ 3).trans (by norm_num)
  have hx : X (path ν t).1 ≤ -34 := by
    unfold X path mass
    dsimp only
    linarith [mul_le_mul_of_nonneg_right hν.2 (pow_nonneg h₀ 3)]
  have hr : radius (path ν t).1 = -X (path ν t).1 := by
    rw [radius, show Y (path ν t).1 = 0 by rfl, zero_mul, add_zero, ← sq,
      Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith)]
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · change 1 + t * ν ∈ Icc _ _
    constructor <;> linarith [mul_le_mul_of_nonneg_left hν.1 h₀, mul_le_mul_of_nonneg_left hν.2 h₀]
  · change (t + ν * t ^ 2 / 2) / 1650 ∈ Icc _ _
    constructor
    · linarith [mul_le_mul_of_nonneg_right hν.1 (sq_nonneg t), mul_le_mul_of_nonneg_left h₁ h₀]
    · linarith [mul_le_mul_of_nonneg_right hν.2 (sq_nonneg t)]
  · rw [margin, radiusBound, hr]
    linarith
  · rw [N, hr, div_eq_iff (by linarith)]
    simp [P, show angle (path ν t).1 = 0 by rfl]

variable {y : Aug}

/-- All speed, yaw, angular acceleration, force and first speed-level bounds. -/
theorem Bounds.limits (b : Bounds y) :
    stateLimits y.1 ∧ inputLimits (0, y.2) ∧ y.2 / mass + V y.1 ∈ Icc 0 speedMax := by
  norm_num [stateLimits, inputLimits, b.straight, speedMax, yawMax, angularMax, mass, forceMax]
  split_ands <;> linarith [b.force.1, b.force.2, b.speed.1, b.speed.2]

theorem Bounds.noncentral (b : Bounds y) : radius y.1 ≠ 0 := by
  have h := b.clear
  rw [margin, radiusBound] at h
  linarith

/-- The corrected third-order row reduces to a radial expression here. -/
theorem Bounds.obstacle (b : Bounds y) (μ : ℝ) :
    printed mass radiusBound y.1 (0, y.2) μ + omitted mass y.1 y.2 =
      margin radiusBound y.1 - 3 * V y.1 - (3 * y.2 + μ) / mass := by
  simp only [printed, omitted, driftThree, driftTwo, driftH, driftN, H, rate, b.radial,
    b.straight]
  ring

theorem Bounds.region (b : Bounds y) (t : ℝ) :
    y ∈ (augmented mass).hocbfRegion (lifted radiusBound) unitGains 3 t := by
  apply mem_hocbfRegion_iff.mpr
  intro i hi
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact (by norm_num : (0 : ℝ) ≤ 29).trans b.clear
  · rw [show y = (y.1, y.2) from rfl, first mass radiusBound b.noncentral, rate, b.radial]
    linarith [b.clear, b.speed.2]
  · rw [show y = (y.1, y.2) from rfl, second_level mass radiusBound b.noncentral]
    simp only [second, driftTwo, driftN, H, b.radial, b.straight, rate, mass]
    ring_nf
    linarith [b.clear, b.force.2, b.speed.2]

/-- The five other checks hold even when the lower speed row fails.
The upper auxiliary force row is kept separate as it can bind at large μ. -/
theorem Bounds.other_rows (b : Bounds y) {μ : ℝ} (hμ : μ ∈ Icc (-2 : ℝ) 4949) :
    -forceMax - y.2 ≤ μ ∧
    0 ≤ printed mass radiusBound y.1 (0, y.2) μ + omitted mass y.1 y.2 ∧
    (0 : ℝ) ∈ Icc (-angularMax) angularMax ∧ 0 + yaw y.1 ∈ Icc (-yawMax) yawMax ∧
    μ / mass + (2 * (y.2 / mass) + V y.1) ≤ speedMax := by
  rw [b.obstacle]
  norm_num [b.straight, forceMax, angularMax, yawMax, speedMax, mass]
  split_ands <;> linarith [b.clear, b.speed.2, b.force.1, b.force.2, hμ.1, hμ.2]

end
end RobotEffort
