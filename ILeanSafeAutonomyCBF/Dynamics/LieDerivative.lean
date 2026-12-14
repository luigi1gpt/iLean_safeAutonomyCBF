module

public import ILeanSafeAutonomyCBF.Dynamics.ControlAffine
public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

/-! # Lie derivatives along the drift and input directions -/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (S : ControlAffineSystem E U)

/-- Lie derivative along the drift. -/
def lieF (b : E → ℝ) (x : E) : ℝ := fderiv ℝ b x (S.f x)

/-- Lie derivative along the control directions, viewed as a row acting on inputs. -/
def lieG (b : E → ℝ) (x : E) : U →L[ℝ] ℝ := (fderiv ℝ b x).comp (S.g x)

end SafeAutonomyCBF.ControlAffineSystem
