module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A moving feedback reference under constant disturbance

Track the midpoint of the planned and measured positions. With the same
planned input, the physical plant loses a quarter unit of speed. The error
rate disturbance is only half the physical one.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.FreeOCP.Tracking

namespace IntegralDemo.MovingReference

noncomputable section

def plant := QuadraticTrip.P (fun _ ↦ 0) (fun _ ↦ le_rfl) 2

def L := ContinuousLinearMap.id ℝ ℝ
def R : ℝ × ℝ →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)

def D : plant.Tracking where
  plan := QuadraticTrip.trip 1
  time := one_pos
  w _ := -1 / 4
  h u z x := FeedbackReference.affineControl ({()} : Finset Unit)
    (fun _ ↦ 1) u (fun _ ↦ z) (fun _ ↦ x)
  high _ _ _ := univ

def path : Plan ℝ ℝ := ⟨1, fun s ↦ 3 / 4 * s, fun _ ↦ 1⟩

theorem execution : D.Execution path := by
  refine ⟨rfl, by norm_num [path, plant, QuadraticTrip.P], ?_⟩
  intro t _
  have hd := ((hasDerivAt_id' t).const_mul (3 / 4)).hasDerivWithinAt (s := Icc 0 1)
  norm_num [FreeOCP.Tracking.field, ControlAffineSystem.closedLoop, D, path, plant,
    QuadraticTrip.P, QuadraticTrip.model] at hd ⊢
  exact hd

theorem consistent (s : ℝ) : D.reference s (D.plan.x s) = D.plan.u s :=
  FeedbackReference.affineControl_self ({()} : Finset Unit) (fun _ ↦ 1) _ _

theorem midpoint : D.stateTarget (fun z x ↦ (z + x) / 2) = R := by
  funext q
  simp [stateTarget, D, QuadraticTrip.trip, R]
  ring

theorem state_error (s : ℝ) :
    MovingTarget.error L R (s, path.x s) = -s / 8 := by
  simp [MovingTarget.error, R, L, path]
  ring

theorem rate (s : ℝ) :
    MovingTarget.nominal plant.sys L R (s, path.x s) (path.u s) = 0 ∧
    MovingTarget.perturbation L R (s, path.x s) (D.w s) = -1 / 8 := by
  unfold MovingTarget.nominal MovingTarget.perturbation
  rw [R.hasFDerivAt.fderiv]
  norm_num [R, L, plant, QuadraticTrip.P, QuadraticTrip.model, D, path]

theorem slope (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ MovingTarget.error L R (t, path.x t))
      (-1 / 8) (Icc 0 1) s := by
  have hd := MovingTarget.along (ℓ := L) (S := plant.sys) (u := path.u)
    (w := D.w) (R := R) execution.solution hs R.differentiableAt
  rwa [(rate s).1, (rate s).2, zero_add] at hd

theorem budget (s : ℝ) :
    |MovingTarget.perturbation L R (s, path.x s) (D.w s)| ≤ 1 / 8 := by
  rw [(rate s).2]
  norm_num

theorem row (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    path.u s ∈ softInputs (P := plant) L R 1 (1 / 8) (fun _ ↦ 3 / 64) s (path.x s) := by
  simp only [softInputs, mem_ofPred_eq, state_error, (rate s).1]
  rw [abs_div, abs_neg, abs_of_nonneg hs.1, abs_of_pos (by norm_num : (0:ℝ) < 8)]
  nlinarith [hs.1, hs.2]

theorem estimate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    MovingTarget.error L R (t, path.x t) ^ 2 ≤ MovingError.envelope 0 1 (3 / 64) t := by
  have h := execution.robust_estimate (t := t) ht zero_lt_one
    (fun _ _ ↦ R.differentiableAt)
    (fun s hs ↦ row s (Icc_subset_Icc_right ht.2 hs))
    (fun _ _ ↦ le_rfl) (fun s _ ↦ budget s)
  have hi : MovingTarget.error L R (plant.t₀, plant.initial) = 0 := by
    simp [MovingTarget.error, R, L, plant, QuadraticTrip.P]
  rwa [hi, show plant.t₀ = 0 by rfl, sub_zero] at h

theorem planned_gap :
    |path.x 1 - D.plan.x 1| ≤ Real.sqrt (MovingError.envelope 0 1 (3 / 64) 1) + 1 / 8 := by
  have h := estimate 1 (right_mem_Icc.mpr zero_le_one)
  rw [← midpoint] at h
  exact plan_error_le h (by norm_num [L, D, path, QuadraticTrip.trip])

end

end IntegralDemo.MovingReference
