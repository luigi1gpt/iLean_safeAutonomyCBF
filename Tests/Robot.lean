module

import Examples.RobotAttainment
import Examples.RobotLimits
import Examples.RobotHold
import Examples.RobotSteering
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Section 3.5. Regression checks and a counterexample to compulsory zero steering

A synthetic affine request w + δ ≥ 0.2 produces nonzero optimal angular
acceleration at rest even though both obstacle rows ignore that coordinate.
No claim is made about the unspecified tracking criterion in the simulation.
-/

open Set SafeAutonomyCBF Examples.Unicycle Examples.Robot

namespace RobotTests

noncomputable section

example :
    ¬ (sys mass).HasRelativeDegreeSetOn (margin radiusBound) univ directions orders ∧
    ¬ (augmented mass).HasRelativeDegreeSetOn (liftedMargin radiusBound) univ directions
      (fun _ ↦ 3) :=
  channel_degeneracy (mem_univ _) (mem_univ _)

example (t : ℝ) :
    initialAug ∈ (augmented mass).hocbfRegion (lifted radiusBound) unitGains 3 t :=
  ControlAffineSystem.mem_hocbfRegion_iff.mpr fun i hi ↦ by
    rw [initial_levels t i hi]
    norm_num

/-- A second rest point, now with tangential heading. Relative to the
obstacle this point lies on the boundary, not at the centre. -/
def sideways : State := (0, 5, 0, 0, 0)

theorem blind_spot (t : ℝ) (soft : AffineConstraint Input) :
    stateLimits sideways ∧ margin radiusBound sideways = 0 ∧
    (ordinaryQP t sideways soft rateEffort).IsFeasible ∧
    (integralQP t (sideways, 0) soft rateEffort).IsFeasible ∧
    ¬ (sys mass).HasRelativeDegreeOn (margin radiusBound) {sideways} 2 ∧
    ¬ (augmented mass).HasRelativeDegreeOn (liftedMargin radiusBound) {(sideways, 0)} 3 := by
  have hd : radius sideways = 5 := by
    norm_num [radius, X, Y, sideways, Real.sqrt_eq_iff_eq_sq]
  have hr : radius sideways ≠ 0 := by rw [hd]; norm_num
  have hn : N sideways = 0 := by rw [N, hd]; norm_num [sideways, P, angle, X, Y]
  have hv : V sideways = 0 := rfl
  have hy : yaw sideways = 0 := rfl
  refine ⟨?_, ?_, ⟨((0, 0), soft.linear (0, 0) - soft.bound), ?_⟩,
    ⟨((0, 0), soft.linear (0, 0) - soft.bound), ?_⟩, ?_, ?_⟩
  · norm_num [stateLimits, hv, hy, speedMax, yawMax]
  · norm_num [margin, hd, radiusBound]
  · rw [ordinary_iff t soft rateEffort hr]
    norm_num [second, driftTwo, rate, margin, hd, hv, hy, radiusBound, inputLimits,
      mass, forceMax, angularMax, speedMax, yawMax]
  · rw [integral_iff t soft rateEffort hr]
    norm_num [printed, omitted, driftThree, driftTwo, rate, margin, hd, hv, hy, radiusBound,
      mass, forceMax, angularMax, speedMax, yawMax]
  · intro h
    apply h.leading sideways (mem_singleton _)
    apply ContinuousLinearMap.ext
    intro u
    simp [row_two mass radiusBound hr, hn]
  · intro h
    apply h.leading (sideways, 0) (mem_singleton _)
    apply ContinuousLinearMap.ext
    intro u
    simp [lifted_row_three mass radiusBound (y := (sideways, 0)) hr, hn, hv]

example (t : ℝ) (soft : AffineConstraint Input) :
    (ordinaryQP t tangent soft rateEffort).IsFeasible ∧
    (∃ δ, (integralQP t (tangent, -mass) soft rateEffort).Feasible ((0.1, mass), δ)) ∧
    ¬ ∃ δ, (integralQP t (tangent, -mass) soft rateEffort).Feasible ((-0.1, mass), δ) := by
  have hp := tangent_comparison t soft rateEffort 0.1 (by norm_num [angularMax])
  have hn := tangent_comparison t soft rateEffort (-0.1) (by norm_num [angularMax])
  exact ⟨⟨_, hn.1⟩, hp.2.mpr (by norm_num), hn.2.not.mpr (by norm_num)⟩

/-- Substitution of the explicit hold into the two-step speed comparison. -/
example (soft : AffineConstraint Input) :
    ∀ t ∈ Icc 0 step, stateLimits (motion t).1 ∧ inputLimits (heldInput.1, (motion t).2) ∧
      (motion t).2 / mass + V (motion t).1 ∈ Icc 0 speedMax := by
  refine integral_limits (u := fun _ ↦ heldInput) (y := motion) (soft := fun _ ↦ soft)
    (effort := fun _ ↦ rateEffort) (δ := fun _ ↦ soft.linear heldInput - soft.bound)
    motion_solution ?_ ?_ ?_ (fun _ ht ↦ (motion_feasible ht soft rateEffort).2)
  · rw [motion_start]; exact initial_data.2.2.2.2.1
  · rw [motion_start]; exact initial_data.2.2.2.2.2.2
  · norm_num [motion, V, speedMax]

/-- The physical input in the ordinary program must use the ramp. -/
example (soft : AffineConstraint Input) :
    ∀ t ∈ Icc 0 step, stateLimits (motion t).1 ∧ inputLimits (0, mass * t) := by
  refine ordinary_limits (u := fun t ↦ (0, mass * t)) (x := fun t ↦ (motion t).1)
    (soft := fun _ ↦ soft) (effort := fun _ ↦ rateEffort)
    (δ := fun t ↦ soft.linear (0, mass * t) - soft.bound)
    projected_solution ?_ (fun _ ht ↦ (motion_feasible ht soft rateEffort).1)
  rw [motion_start]
  exact initial_data.2.2.2.2.1

def turnRequest : AffineConstraint Input :=
  ⟨-ContinuousLinearMap.fst ℝ ℝ ℝ, -0.2⟩

private theorem lower_bound {w v δ : ℝ}
    (h : turnRequest.linear (w, v) - turnRequest.bound ≤ δ) :
    rateEffort (0.1, 0) + 1 * 0.1 ^ 2 ≤ rateEffort (w, v) + 1 * δ ^ 2 := by
  change -w - -0.2 ≤ δ at h
  simp only [rateEffort]
  nlinarith [sq_nonneg (w - 0.1), sq_nonneg (δ - 0.1), sq_nonneg v]

/-- The unique pointwise optimizer steers in both models. Its first
coordinate is nonzero even though it has zero effect on the obstacle rows. -/
theorem turn_optimal (t : ℝ) :
    (ordinaryQP t initial turnRequest rateEffort).IsOptimal ((0.1, 0), 0.1) ∧
    (integralQP t initialAug turnRequest rateEffort).IsOptimal ((0.1, 0), 0.1) := by
  constructor
  · constructor
    · have h := (initial_turn t turnRequest rateEffort).1
      rw [show turnRequest.linear (0.1, 0) - turnRequest.bound = 0.1 from
        by change -(0.1 : ℝ) - -0.2 = 0.1; norm_num] at h
      exact h
    · rintro ⟨⟨w, v⟩, δ⟩ hf
      exact lower_bound (w := w) (v := v) (δ := δ) hf.2
  · constructor
    · rw [initialAug, integral_iff t turnRequest rateEffort noncentral]
      simp only [printed, driftThree, driftTwo, omitted, rate, margin, initial_radius,
        show V initial = 0 by rfl, show yaw initial = 0 by rfl]
      norm_num [turnRequest, angularMax, forceMax, mass, speedMax, yawMax, radiusBound]
    · rintro ⟨⟨w, v⟩, δ⟩ hf
      exact lower_bound (w := w) (v := v) (δ := δ) hf.2

/-- If the soft row also ignores steering, both optimizers must have w=0. -/
example {t w s δ : ℝ} {soft : AffineConstraint Input} (h : soft.linear (1, 0) = 0) :
    ((ordinaryQP t initial soft rateEffort).IsOptimal ((w, s), δ) → w = 0) ∧
    ((integralQP t initialAug soft (rawEffort 0)).IsOptimal ((w, s), δ) → w = 0) := by
  have hy := initial_data.2.2.2.2.1.2
  exact ⟨ordinary_zero_steering noncentral hy h rate_penalizes,
    integral_zero_steering noncentral hy (by rw [show V initial = 0 by rfl, zero_mul])
      h (raw_penalizes 0)⟩

end
end RobotTests
