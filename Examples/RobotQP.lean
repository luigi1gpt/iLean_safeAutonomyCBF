module

public import Examples.Robot
public import ILeanSafeAutonomyCBF.Synthesis.HOCBFQP
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section 3.5. Hard rows of the two robot programs

The soft row and effort are parameters. The slack penalty is normalized to one.
The ordinary speed bounds use one derivative, the augmented speed bounds two.
Force is a state in the second problem, with its own two auxiliary rows.
The current state bounds and lower levels must still be checked separately.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.Unicycle

namespace Examples.Robot

@[expose] public noncomputable section

/-- The two inequalities for a scalar expression with a fixed offset. -/
def strip (L : Input →L[ℝ] ℝ) (c l h : ℝ) : Bool → AffineConstraint Input
  | false => ⟨-L, -(l - c)⟩
  | true => ⟨L, h - c⟩

theorem strip_iff (L : Input →L[ℝ] ℝ) (c l h : ℝ) (u : Input) :
    (∀ i, u ∈ (strip L c l h i).inputs) ↔ L u + c ∈ Icc l h := by
  simp [Bool.forall_bool, strip, AffineConstraint.inputs, le_sub_iff_add_le]

/-- Angular acceleration and the first-order yaw-rate barrier. -/
def steering (z : State) : Bool ⊕ Bool → AffineConstraint Input :=
  Sum.elim (strip (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 (-angularMax) angularMax)
    (strip (ContinuousLinearMap.fst ℝ ℝ ℝ) (yaw z) (-yawMax) yawMax)

/-- For the speed chain the next free derivative is always the second
decision component divided by mass. -/
def speedRows (c : ℝ) : Bool → AffineConstraint Input :=
  strip (mass⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) c 0 speedMax

def originalRows (z : State) : (Bool ⊕ Bool) ⊕ (Bool ⊕ Bool) → AffineConstraint Input :=
  Sum.elim (steering z) (Sum.elim
    (strip (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 (-forceMax) forceMax) (speedRows (V z)))

def liftedRows (y : Aug) : (Bool ⊕ Bool) ⊕ Bool → AffineConstraint Input :=
  Sum.elim (steering y.1) (speedRows (2 * (y.2 / mass) + V y.1))

theorem steering_iff (z : State) (u : Input) :
    (∀ i, u ∈ (steering z i).inputs) ↔
      u.1 ∈ Icc (-angularMax) angularMax ∧ u.1 + yaw z ∈ Icc (-yawMax) yawMax := by
  simp only [steering, Sum.forall, Sum.elim_inl, Sum.elim_inr, strip_iff, add_zero]
  rfl

theorem speedRows_iff (c : ℝ) (u : Input) :
    (∀ i, u ∈ (speedRows c i).inputs) ↔ u.2 / mass + c ∈ Icc 0 speedMax := by
  rw [speedRows, strip_iff]
  simp [div_eq_mul_inv, mul_comm]

/-- The input is (angular acceleration, force). -/
def ordinaryQP (t : ℝ) (z : State) (soft : AffineConstraint Input) (effort : Input → ℝ) :=
  (sys mass).hocbfQP (margin radiusBound ∘ Prod.snd) unitGains 2 (t, z)
    (originalRows z) soft effort 1 zero_le_one

/-- The input is now (angular acceleration, force rate). -/
def integralQP (t : ℝ) (y : Aug) (soft : AffineConstraint Input) (effort : Input → ℝ) :=
  (extension mass (-forceMax) forceMax).ihocbfQP (margin radiusBound) unitGains 3 (t, y)
    (liftedRows y) soft effort 1 zero_le_one

variable {z : State} (t : ℝ) (soft : AffineConstraint Input) (effort : Input → ℝ)

theorem ordinary_iff (hr : radius z ≠ 0) (w s δ : ℝ) :
    (ordinaryQP t z soft effort).Feasible ((w, s), δ) ↔
      0 ≤ second mass radiusBound z s ∧ inputLimits (w, s) ∧
      w + yaw z ∈ Icc (-yawMax) yawMax ∧ s / mass + V z ∈ Icc 0 speedMax ∧
      soft.linear (w, s) - soft.bound ≤ δ := by
  rw [ordinaryQP, hocbfQP_feasible_iff, Sum.forall]
  simp only [hocbfInputs, mem_ofPred_eq, ordinary_value hr, originalRows, Sum.elim_inl,
    Sum.elim_inr, steering_iff, inputLimits]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, strip_iff, speedRows_iff, add_zero,
    show (ContinuousLinearMap.snd ℝ ℝ ℝ) (w, s) = s by rfl]
  rw [and_iff_right (show (w, s) ∈ (sys mass).inputs from mem_univ _)]
  tauto

theorem integral_iff (hr : radius z ≠ 0) (s w ν δ : ℝ) :
    (integralQP t (z, s) soft effort).Feasible ((w, ν), δ) ↔
      ν ∈ Icc (-forceMax - s) (forceMax - s) ∧
      0 ≤ printed mass radiusBound z (w, s) ν + omitted mass z s ∧
      w ∈ Icc (-angularMax) angularMax ∧ w + yaw z ∈ Icc (-yawMax) yawMax ∧
      ν / mass + (2 * (s / mass) + V z) ∈ Icc 0 speedMax ∧
      soft.linear (w, ν) - soft.bound ≤ δ := by
  rw [integralQP, IntegralExtension.ihocbfQP_feasible_iff, Sum.forall]
  simp only [joint_input_iff mass (-forceMax) forceMax radiusBound t hr, liftedRows,
    Sum.elim_inl, Sum.elim_inr, steering_iff, speedRows_iff, and_assoc]

/-- Both hard sets at the initial state admit nonzero angular acceleration.
A free slack accommodates any specified affine tracking row. -/
theorem initial_turn :
    (ordinaryQP t initial soft effort).Feasible
      ((0.1, 0), soft.linear (0.1, 0) - soft.bound) ∧
    (integralQP t initialAug soft effort).Feasible
      ((0.1, mass), soft.linear (0.1, mass) - soft.bound) := by
  rw [ordinary_iff t soft effort noncentral, initialAug, integral_iff t soft effort noncentral]
  simp only [second, driftTwo, driftThree, printed, omitted, rate, margin,
    show V initial = 0 by rfl, show yaw initial = 0 by rfl, initial_radius, initial_projection]
  norm_num [radiusBound, inputLimits, angularMax, forceMax, yawMax, speedMax, mass]

/-- A tangential velocity on the obstacle boundary, in relative coordinates. -/
def tangent : State := (0, 5, 1, 0, 0)

theorem tangent_radius : radius tangent = 5 := by
  norm_num [radius, X, Y, tangent, Real.sqrt_eq_iff_eq_sq]

theorem tangent_noncentral : radius tangent ≠ 0 := by rw [tangent_radius]; norm_num

theorem tangent_data :
    stateLimits tangent ∧ inputLimits (0.1, -mass) ∧ inputLimits (-0.1, -mass) ∧
    -mass / mass + V tangent ∈ Icc 0 speedMax ∧
    margin radiusBound tangent = 0 ∧ rate tangent = 0 ∧
    second mass radiusBound tangent (-mass) = 1 / 5 := by
  simp only [second, driftTwo, driftN, rate, margin, H, K, N, tangent_radius]
  norm_num [stateLimits, inputLimits, angularMax, forceMax, mass, speedMax, yawMax,
    radiusBound, V, yaw, P, Q, X, Y, angle, tangent]

/-- At this point the ordinary row is positive for both steering directions.
With force fixed at −M and rate M the corrected augmented row is exactly w. -/
theorem tangent_row (w : ℝ) :
    printed mass radiusBound tangent (w, -mass) mass + omitted mass tangent (-mass) = w := by
  simp only [printed, omitted, driftThree, driftH, driftK, driftTwo, driftN, H, K, rate,
    margin, N, tangent_radius]
  norm_num [mass, radiusBound, V, yaw, P, Q, X, Y, angle, tangent]
  ring

/-- All other hard rows permit both signs in this example. No amount of
slack buys back negative steering in the augmented obstacle row. -/
theorem tangent_comparison (w : ℝ) (hw : w ∈ Icc (-angularMax) angularMax) :
    (ordinaryQP t tangent soft effort).Feasible
      ((w, -mass), soft.linear (w, -mass) - soft.bound) ∧
    ((∃ δ, (integralQP t (tangent, -mass) soft effort).Feasible ((w, mass), δ)) ↔ 0 ≤ w) := by
  have hy : w + yaw tangent ∈ Icc (-yawMax) yawMax := by
    norm_num [mem_Icc, angularMax] at hw
    norm_num [yawMax, yaw, tangent]
    constructor <;> linarith
  have hb := tangent_data.2.2.2.2.2.2
  constructor
  · rw [ordinary_iff t soft effort tangent_noncentral, hb]
    exact ⟨by norm_num, ⟨hw, tangent_data.2.1.2⟩, hy, tangent_data.2.2.2.1, le_rfl⟩
  · constructor
    · rintro ⟨δ, h⟩
      rw [integral_iff t soft effort tangent_noncentral, tangent_row] at h
      exact h.2.1
    · intro h
      refine ⟨soft.linear (w, mass) - soft.bound, ?_⟩
      rw [integral_iff t soft effort tangent_noncentral, tangent_row]
      refine ⟨?_, h, hw, hy, ?_, le_rfl⟩ <;>
        norm_num [V, tangent, mass, forceMax, speedMax]

end
end Examples.Robot
