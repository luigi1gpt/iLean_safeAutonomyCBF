module

import ILeanSafeAutonomyCBF.EventDriven.SampleWindow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! # A noisy velocity reading across a command switch

The old command is zero. Both states are zero at the reset, and the
drift correction is zero. Switching to v changes the plant velocity by
2v and the model velocity by v. A reading of 1/16 must be translated by
v before testing the new hold against the early threshold of 15/16.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace SampleRestart

noncomputable section

def plant (_ u : ℝ) := 2 * u

def model : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := Icc 0 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def x (v t : ℝ) := 2 * v * t
def y (v t : ℝ) := v * t
def velocity (v t : ℝ) := errorRate plant model (x v t) (y v t) v

theorem run {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (T : Set ℝ) :
    IsJointRunOn plant model (fun _ ↦ v) (x v) (y v) T := by
  refine ⟨fun _ _ ↦ hv, ?_, ?_⟩
  · intro t _
    change HasDerivWithinAt (fun s ↦ 2 * v * s) (2 * v) T t
    simpa using ((hasDerivAt_id' t).const_mul (2 * v)).hasDerivWithinAt (s := T)
  · intro t _
    change HasDerivWithinAt (fun s ↦ v * s) (0 + v) T t
    simpa using ((hasDerivAt_id' t).const_mul v).hasDerivWithinAt (s := T)

theorem reset (v : ℝ) : IsModelReset model model (x v 0) 0 (y v 0) 0 :=
  ⟨by simp [x, y], by simp [model]⟩

theorem mismatch (v : ℝ) : resetMismatch plant model model (x v 0) 0 0 v = v := by
  simp [resetMismatch, plant, model, two_mul]

theorem velocity_eq (v t : ℝ) : velocity v t = v := by
  simp [velocity, errorRate, plant, field, model, two_mul]

def limit := earlyThreshold 1 (1 / 16) 0 (1 / 2) (1 / 4)

def translated (v : ℝ) := 1 / 16 - 0 + resetMismatch plant model model (x v 0) 0 0 v

theorem sensor (v : ℝ) : |plant (x v 0) 0 - field model 0 0 - 1 / 16| ≤ 1 / 16 := by
  norm_num [plant, field, model]

/-- Both trajectories end the old hold at the reset state. The old test passes. -/
theorem previous :
    IsJointRunOn plant model (fun _ ↦ 0) (x 0) (y 0) (Icc (-1) 0) ∧
    x 0 0 = 0 ∧ y 0 0 = 0 ∧ |velocity 0 0 - 1 / 16| = 1 / 16 ∧ |(1 / 16 : ℝ)| < limit := by
  refine ⟨run (by norm_num) _, ?_⟩
  norm_num [x, y, velocity_eq, limit, earlyThreshold]

/-- An admissible unit command reaches the velocity face at the switch.
Even changing the sample set cannot supply a strict certificate. -/
theorem unit_failure :
    IsJointRunOn plant model (fun _ ↦ 1) (x 1) (y 1) (Icc 0 (3 / 4)) ∧
    |(1 / 16 : ℝ)| < limit ∧ limit < |translated 1| ∧ |velocity 1 0| = 1 ∧
    ¬ ∃ g : SampleGuard (velocity 1) (Icc 0 (3 / 4)) (1 / 2) (1 / 4), g.Strict 1 := by
  have hit : |velocity 1 0| = 1 := by rw [velocity_eq, abs_one]
  refine ⟨run (by norm_num) _, previous.2.2.2.2, ?_, hit, ?_⟩
  · norm_num [translated, mismatch, limit, earlyThreshold]
  · rintro ⟨g, hg⟩
    exact hit.not_lt (hg.inside (by norm_num))

/-- Both vector fields are spatially constant, so the run gives zero growth. -/
theorem half_face : FaceDwell (velocity (1 / 2)) 1 0 (3 / 4) (1 / 2) 0 := by
  have hrun := run (v := 1 / 2) (by norm_num) (Icc 0 (3 / 4))
  have h := hrun.rate_face (LF := 0) (LA := 0) (VF := 1) (VA := 1)
    (ContinuousLinearMap.id ℝ ℝ) 1 (mapsTo_univ _ _) (mapsTo_univ _ _)
    (LipschitzWith.const _).lipschitzOnWith
    (LipschitzWith.const (0 + 1 / 2 : ℝ)).lipschitzOnWith
    (by intro t _; norm_num [plant]) (by intro t _; norm_num [field, model])
  unfold velocity
  norm_num [errorRate, plant, field, model] at h ⊢
  exact h

theorem half_reading : translated (1 / 2) = 9 / 16 ∧ |translated (1 / 2)| < limit := by
  norm_num [translated, mismatch, limit, earlyThreshold]

theorem half_restart :
    ∃ g : SampleGuard (velocity (1 / 2)) (Icc 0 (3 / 4)) (1 / 2) (1 / 4), g.Strict 1 :=
  (reset (1 / 2)).sampled_rate (F := plant) (x := x (1 / 2)) (y := y (1 / 2))
    (u := 0) (v := 1 / 2) (a := 0) (b := 3 / 4) (m := 1 / 16) (d := 1 / 16)
    (L := 0) (η := 1 / 2) (ContinuousLinearMap.id ℝ ℝ) (sensor (1 / 2)) half_reading.2
    (by norm_num) (by norm_num) le_rfl (by norm_num) half_face

/-- The actual derivative taken inside the new hold is strictly bounded
through the response deadline, including the right side of the reset. -/
theorem half_strict {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 4)) :
    |derivWithin (stateError (x (1 / 2)) (y (1 / 2))) (Icc 0 (3 / 4)) t| < 1 := by
  obtain ⟨g, hg⟩ := half_restart
  rw [derivWithin_stateError (run (v := 1 / 2) (by norm_num) _) (uniqueDiffOn_Icc (by norm_num)) ht]
  exact hg.inside ht

end

end SampleRestart
