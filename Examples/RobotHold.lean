module

public import Examples.RobotQP
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section 3.5. An exact nonstationary hold from the specified initial state

One period with constant augmented decision (0, M). The physical force ramps
linearly. The proofs include the endpoints and check every intermediate time.
This is a feasible witness only, independent of any simulated optimizer.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.Unicycle

namespace Examples.Robot

@[expose] public noncomputable section

def heldInput : Input := (0, mass)

def motion (t : ℝ) : Aug := ((-35 + t ^ 3 / 6, 0, t ^ 2 / 2, 0, 0), mass * t)

theorem motion_start : motion 0 = initialAug := by
  norm_num [motion, initialAug, initial]

theorem motion_end :
    position (motion step).1 = (5 + 1 / 6000, 15) ∧
    V (motion step).1 = 1 / 200 ∧ (motion step).2 = 165 := by
  norm_num [motion, step, mass, position, centre, X, Y, V]

private theorem motion_deriv (t : ℝ) :
    HasDerivAt (fun x ↦ (motion x).1) (t ^ 2 / 2, 0, t, 0, 0) t := by
  have d := hasDerivAt_id' t
  have z := hasDerivAt_const t (0 : ℝ)
  have dx : HasDerivAt (fun x ↦ -35 + x ^ 3 / 6) (t ^ 2 / 2) t := by
    convert! ((d.fun_pow 3).div_const 6).const_add (-35) using 1
    norm_num
    ring
  have dv : HasDerivAt (fun x ↦ x ^ 2 / 2) t t := by
    convert! (d.fun_pow 2).div_const 2 using 1
    norm_num
  exact dx.prodMk (z.prodMk (dv.prodMk (z.prodMk z)))

theorem motion_solution :
    IsSolutionOn ((augmented mass).closedLoop (fun _ ↦ heldInput)) motion (Icc 0 step) := by
  intro t _
  have ds : HasDerivAt (fun x ↦ mass * x) mass t := by
    simpa using (hasDerivAt_id' t).const_mul mass
  rw [closedLoop, augmented_dynamics]
  simp only [flow, V, angle, yaw, motion, heldInput, Real.cos_zero, Real.sin_zero, mul_one,
    mul_zero, mul_div_cancel_left₀ _ mass_pos.ne']
  exact ((motion_deriv t).prodMk ds).hasDerivWithinAt

/-- The projected physical input is time dependent even on this single hold. -/
theorem projected_solution :
    IsSolutionOn ((sys mass).closedLoop (fun p ↦ (0, mass * p.1)))
      (fun t ↦ (motion t).1) (Icc 0 step) := by
  intro t _
  rw [closedLoop, dynamics]
  simp only [flow, V, angle, yaw, motion, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
    mul_div_cancel_left₀ _ mass_pos.ne']
  exact (motion_deriv t).hasDerivWithinAt

variable {t : ℝ} (ht : t ∈ Icc 0 step)
include ht

private theorem powers : t ^ 2 ≤ (1 : ℝ) / 100 ∧ t ^ 3 ≤ (1 : ℝ) / 1000 := by
  constructor
  · exact (pow_le_pow_left₀ ht.1 ht.2 2).trans (by norm_num [step])
  · exact (pow_le_pow_left₀ ht.1 ht.2 3).trans (by norm_num [step])

theorem motion_radius : radius (motion t).1 = 35 - t ^ 3 / 6 := by
  simp only [radius, X, Y, motion, mul_zero, add_zero]
  rw [← sq, Real.sqrt_sq_eq_abs]
  rw [abs_of_nonpos (by linarith [(powers ht).2])]
  ring

theorem motion_noncentral : radius (motion t).1 ≠ 0 := by
  rw [motion_radius ht]
  linarith [(powers ht).2]

theorem motion_projection : N (motion t).1 = -1 ∧ K (motion t).1 = 0 := by
  rw [N, div_eq_iff (motion_noncentral ht), K, motion_radius ht]
  simp only [P, Q, X, Y, angle, motion, Real.cos_zero, Real.sin_zero]
  constructor <;> ring

/-- The original and corrected augmented values, respectively. -/
theorem motion_rows :
    second mass radiusBound (motion t).1 (motion t).2 = 30 - t ^ 3 / 6 - t ^ 2 - t ∧
    printed mass radiusBound (motion t).1 (0, (motion t).2) mass +
      omitted mass (motion t).1 (motion t).2 = 29 - t ^ 3 / 6 - 3 * t ^ 2 / 2 - 3 * t := by
  simp only [second, printed, omitted, driftThree, driftTwo, driftN, driftH, H, rate, margin,
    (motion_projection ht).1, (motion_projection ht).2, motion_radius ht, radiusBound,
    show V (motion t).1 = t ^ 2 / 2 by rfl, show yaw (motion t).1 = 0 by rfl,
    show (motion t).2 = mass * t by rfl, mass]
  constructor <;> ring

/-- Actual state limits, physical input limits, and the lower speed levels. -/
theorem motion_limits :
    stateLimits (motion t).1 ∧ inputLimits (0, (motion t).2) ∧
    (motion t).2 / mass + V (motion t).1 ∈ Icc 0 speedMax := by
  have h := ht.2
  unfold step at h
  norm_num [stateLimits, inputLimits, V, yaw, motion, speedMax, yawMax, forceMax, angularMax,
    mass]
  split_ands <;> linarith [ht.1, sq_nonneg t, (powers ht).1]

theorem motion_clearance :
    margin radiusBound (motion t).1 = 30 - t ^ 3 / 6 ∧
    30 - 1 / 6000 ≤ margin radiusBound (motion t).1 := by
  rw [margin, motion_radius ht, radiusBound]
  constructor <;> linarith [(powers ht).2]

theorem motion_region :
    motion t ∈ (augmented mass).hocbfRegion (lifted radiusBound) unitGains 3 t := by
  apply mem_hocbfRegion_iff.mpr
  intro i hi
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact le_trans (by norm_num) (motion_clearance ht).2
  · rw [first mass radiusBound (motion_noncentral ht), rate, (motion_projection ht).1]
    linarith [(motion_clearance ht).2, (powers ht).1, show V (motion t).1 = t ^ 2 / 2 by rfl]
  · rw [second_level mass radiusBound (motion_noncentral ht), (motion_rows ht).1]
    linarith [(powers ht).1, (powers ht).2, show t ≤ 1 / 10 from ht.2]

/-- Pointwise feasible throughout the hold, with a slack for any soft row.
The ordinary witness uses the actual ramping force. -/
theorem motion_feasible (soft : AffineConstraint Input) (effort : Input → ℝ) :
    (ordinaryQP t (motion t).1 soft effort).Feasible
      ((0, (motion t).2), soft.linear (0, (motion t).2) - soft.bound) ∧
    (integralQP t (motion t) soft effort).Feasible
      (heldInput, soft.linear heldInput - soft.bound) := by
  have h := ht.2
  unfold step at h
  obtain ⟨_, hu, hv⟩ := motion_limits ht
  have hy : 0 + yaw (motion t).1 ∈ Icc (-yawMax) yawMax := by
    norm_num [motion, yaw, yawMax]
  constructor
  · rw [ordinary_iff t soft effort (motion_noncentral ht), (motion_rows ht).1]
    exact ⟨by linarith [(powers ht).1, (powers ht).2], hu, hy, hv, le_rfl⟩
  · apply (integral_iff t soft effort (motion_noncentral ht) (motion t).2 0 mass _).mpr
    rw [(motion_rows ht).2]
    refine ⟨?_, ?_, hu.1, hy, ?_, le_rfl⟩
    · norm_num [motion, forceMax, mass]
      constructor <;> linarith [ht.1]
    · linarith [(powers ht).1, (powers ht).2]
    · norm_num [motion, V, mass, speedMax]
      constructor <;> linarith [ht.1, sq_nonneg t, (powers ht).1]

end
end Examples.Robot
