module

import all Tests.Robot
import all Tests.Counterexamples.RobotObjective
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # Section 3.5. A soft steering request breaks symmetry from rest

The cost, initial data, and hard rows are the same in each pair of trials.
The optimal nonzero angular acceleration produces a rotation in place.
This witness makes no claim about progress toward the goal.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.Unicycle Examples.Robot
open RobotObjective

namespace RobotTests

noncomputable section

private theorem unique_pair {t : ℝ} {soft : AffineConstraint Input} {p : Input × ℝ}
    (hp : (ordinaryQP t initial soft rateEffort).IsOptimal p ∧
      (integralQP t initialAug soft rateEffort).IsOptimal p) (z : Input × ℝ) :
    ((ordinaryQP t initial soft rateEffort).IsOptimal z ↔ z = p) ∧
    ((integralQP t initialAug soft rateEffort).IsOptimal z ↔ z = p) := by
  obtain ⟨ho, hi⟩ := initial_unique t soft
  exact ⟨⟨fun h ↦ ho.unique h hp.1, fun h ↦ h.symm ▸ hp.1⟩,
    ⟨fun h ↦ hi.unique h hp.2, fun h ↦ h.symm ▸ hp.2⟩⟩

/-- With the neutral row, both programs have a unique zero decision. -/
theorem neutral_unique (t : ℝ) (z : Input × ℝ) :
    ((ordinaryQP t initial neutral rateEffort).IsOptimal z ↔ z = ((0, 0), 0)) ∧
    ((integralQP t initialAug neutral rateEffort).IsOptimal z ↔ z = ((0, 0), 0)) := by
  apply unique_pair
  constructor
  · constructor
    · rw [ordinary_iff t neutral rateEffort noncentral]
      norm_num [second, driftTwo, rate, margin, initial_radius, show V initial = 0 by rfl,
        show yaw initial = 0 by rfl, inputLimits, speedMax, angularMax, forceMax, yawMax,
        radiusBound, mass, neutral]
    · rintro ⟨⟨w, s⟩, δ⟩ _
      change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 * 0 ^ 2 ≤ w ^ 2 + s ^ 2 + 1 * δ ^ 2
      linarith [sq_nonneg w, sq_nonneg s, sq_nonneg δ]
  · refine ⟨(zero_optimal t).1, ?_⟩
    rintro ⟨⟨w, ν⟩, δ⟩ _
    change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 * 0 ^ 2 ≤ w ^ 2 + ν ^ 2 + 1 * δ ^ 2
    linarith [sq_nonneg w, sq_nonneg ν, sq_nonneg δ]

/-- The new soft constraint violates precisely the steering-independence hypothesis. -/
theorem turn_unique (t : ℝ) (z : Input × ℝ) :
    neutral.linear (1, 0) = 0 ∧ turnRequest.linear (1, 0) = -1 ∧
    ((ordinaryQP t initial turnRequest rateEffort).IsOptimal z ↔ z = ((0.1, 0), 0.1)) ∧
    ((integralQP t initialAug turnRequest rateEffort).IsOptimal z ↔ z = ((0.1, 0), 0.1)) :=
  ⟨by simp [neutral], by simp [turnRequest], unique_pair (turn_optimal t) z⟩

/-- This initial decision keeps speed and force zero but rotates the body. -/
def rotation (t : ℝ) : State := (-35, 0, 0, t ^ 2 / 20, t / 10)

theorem rotation_start : rotation 0 = initial := by norm_num [rotation, initial]

private theorem rotation_deriv (t : ℝ) :
    HasDerivAt rotation (flow (rotation t) 0 0.1) t := by
  have d := hasDerivAt_id' t
  have z := hasDerivAt_const t (0 : ℝ)
  have ha : HasDerivAt (fun r ↦ r ^ 2 / 20) (t / 10) t := by
    convert! (d.fun_pow 2).div_const 20 using 1
    ring
  have hw : HasDerivAt (fun r ↦ r / 10) 0.1 t := by
    convert! d.div_const 10 using 1
    norm_num
  simp only [flow, show V (rotation t) = 0 by rfl, zero_mul]
  exact (hasDerivAt_const t (-35 : ℝ)).prodMk (z.prodMk (z.prodMk (ha.prodMk hw)))

theorem rotation_solutions (h : ℝ) :
    IsSolutionOn ((sys mass).closedLoop (fun _ ↦ (0.1, 0))) rotation (Icc 0 h) ∧
    IsSolutionOn ((augmented mass).closedLoop (fun _ ↦ (0.1, 0)))
      (fun t ↦ (rotation t, 0)) (Icc 0 h) := by
  constructor <;> intro t _
  · rw [closedLoop, dynamics]
    simp only [zero_div]
    exact (rotation_deriv t).hasDerivWithinAt
  · rw [closedLoop, augmented_dynamics]
    simp only [zero_div]
    exact ((rotation_deriv t).prodMk (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt

theorem rotation_positive {t : ℝ} (ht : 0 < t) :
    0 < yaw (rotation t) ∧ 0 < angle (rotation t) :=
  ⟨div_pos ht (by norm_num), div_pos (sq_pos_of_pos ht) (by norm_num)⟩

/-- Both physical input components, yaw rate, speed and obstacle clearance
are admissible over the specified first hold. Position stays fixed. -/
theorem rotation_limits {t : ℝ} (ht : t ∈ Icc 0 step) :
    stateLimits (rotation t) ∧ inputLimits (0.1, 0) ∧
    margin radiusBound (rotation t) = 30 ∧ position (rotation t) = (5, 15) := by
  have hr : radius (rotation t) = 35 := initial_radius
  refine ⟨?_, ?_, ?_, initial_data.1⟩
  · norm_num [stateLimits, V, yaw, rotation, speedMax, yawMax]
    constructor <;> linarith [ht.1, show t ≤ 1 / 10 from ht.2]
  · norm_num [inputLimits, angularMax, forceMax, mass]
  · norm_num [margin, hr, radiusBound]

/-- Rechecking the held decision at every intermediate state gives an
optimum in each model for this particular soft request and cost. -/
theorem rotation_optimal {t : ℝ} (ht : t ∈ Icc 0 step) :
    (ordinaryQP t (rotation t) turnRequest rateEffort).IsOptimal ((0.1, 0), 0.1) ∧
    (integralQP t (rotation t, 0) turnRequest rateEffort).IsOptimal ((0.1, 0), 0.1) := by
  have hr : radius (rotation t) ≠ 0 := noncentral
  have hv : V (rotation t) = 0 := rfl
  have hy : 0.1 + yaw (rotation t) ∈ Icc (-yawMax) yawMax := by
    norm_num [yaw, rotation, yawMax]
    constructor <;> linarith [ht.1, show t ≤ 1 / 10 from ht.2]
  have hs : turnRequest.linear (0.1, 0) - turnRequest.bound ≤ 0.1 := by
    change -(0.1 : ℝ) - -0.2 ≤ 0.1
    norm_num
  obtain ⟨_, hu, hm, _⟩ := rotation_limits ht
  constructor
  · constructor
    · rw [ordinary_iff t turnRequest rateEffort hr]
      refine ⟨?_, hu, hy, ?_, hs⟩
      · norm_num [second, driftTwo, rate, hv, hm]
      · norm_num [hv, speedMax]
    · rintro ⟨⟨w, s⟩, δ⟩ hf
      exact lower_bound (w := w) (v := s) (δ := δ) hf.2
  · constructor
    · rw [integral_iff t turnRequest rateEffort hr]
      refine ⟨?_, ?_, hu.1, hy, ?_, hs⟩
      · norm_num [mass, forceMax]
      · norm_num [printed, omitted, driftThree, driftTwo, rate, hv, hm]
      · norm_num [hv, speedMax]
    · rintro ⟨⟨w, ν⟩, δ⟩ hf
      exact lower_bound (w := w) (v := ν) (δ := δ) hf.2

end

end RobotTests
