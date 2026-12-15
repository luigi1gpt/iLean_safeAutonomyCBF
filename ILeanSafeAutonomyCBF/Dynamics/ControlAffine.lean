module

public import Mathlib.Analysis.Normed.Operator.Basic

set_option linter.style.header false

/-! # Control-affine systems and feedback (Equation (2.11)) -/

@[expose] public noncomputable section

namespace SafeAutonomyCBF

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Equation (2.11) on the ambient space. State constraints are checked along solutions. -/
structure ControlAffineSystem (E U : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] where
  f : E → E
  g : E → U →L[ℝ] E
  inputs : Set U
  closed_inputs : IsClosed inputs
  drift_lip : LocallyLipschitz f
  gain_lip : LocallyLipschitz g

/-- The vector field after substituting a particular controller into (2.11). -/
def ControlAffineSystem.closedLoop (S : ControlAffineSystem E U) (k : ℝ × E → U)
    (p : ℝ × E) : E :=
  S.f p.2 + S.g p.2 (k p)

end SafeAutonomyCBF
