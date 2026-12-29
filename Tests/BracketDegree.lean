module

import all Tests.Counterexamples.PowerRegularity
import ILeanSafeAutonomyCBF.Dynamics.DegreeBracket
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Output regularity and two successive Lie brackets at degree three

Only the raw output and smooth affine field of the triple integrator are used.
No regularity of the fractional-power gain in counterexample 108 is assumed.
-/

open Set SafeAutonomyCBF.ControlAffineSystem PowerRegularityTests

namespace BracketDegreeTests

theorem drift_smooth (z : State) : ContDiffAt ℝ (3 : ℕ) S.f z := by
  change ContDiffAt ℝ (3 : ℕ) (fun w : State ↦ (w.2.1, w.2.2, (0 : ℝ))) z
  fun_prop

theorem gain_smooth (z : State) : ContDiffAt ℝ (3 : ℕ) S.g z := contDiffAt_const

theorem regular (z : State) : fderiv ℝ X z ≠ 0 :=
  degree.output_regular (by simp) X.contDiff.contDiffAt (drift_smooth z) (gain_smooth z)

/-- One bracket is insufficient to move the output. -/
theorem first_zero (z : State) (u : ℝ) : fderiv ℝ X z (S.inputBracket u 1 z) = 0 := by
  have h := degree.bracket_identity (x := z) (by simp) X.contDiff.contDiffAt
    (drift_smooth z) (gain_smooth z) u (by decide : 0 + 1 < 3)
  rw [degree.lower (0 + 1) (by decide) z (mem_univ z)] at h
  exact h

/-- Moving the second drift derivative to the input field recovers the full input. -/
theorem second (z : State) (u : ℝ) : fderiv ℝ X z (S.inputBracket u 2 z) = u := by
  have h := degree.bracket_identity (x := z) (by simp) X.contDiff.contDiffAt
    (drift_smooth z) (gain_smooth z) u (by decide : 0 + 2 < 3)
  change fderiv ℝ X z (S.inputBracket u 2 z) = S.lieG (S.lieF (S.lieF X)) z u at h
  rw [driftX, driftY, leading] at h
  exact h

theorem unit_coefficient (z : State) : X (S.inputBracket 1 2 z) = 1 := by
  simpa only [X.hasFDerivAt.fderiv] using second z 1

end BracketDegreeTests
