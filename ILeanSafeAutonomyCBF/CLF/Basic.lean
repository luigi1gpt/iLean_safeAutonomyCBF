module

public import ILeanSafeAutonomyCBF.Dynamics.LieDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.EReal.Basic

set_option linter.style.header false

/-!
# Exponentially stabilizing control Lyapunov functions (Definition 2.4)

Equation (2.16) takes an infimum over admissible inputs. A controller selects
an actual input, so its pointwise constraint is recorded separately.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (S : ControlAffineSystem E U)

/-- The expression inside the infimum in (2.16), evaluated at an actual input. -/
def clfValue (V : E → ℝ) (c₃ : ℝ) (x : E) (u : U) : ℝ :=
  S.lieF V x + S.lieG V x u + c₃ * V x

/-- Admissible inputs that achieve the requested Lyapunov decrease at x. -/
def clfInputs (V : E → ℝ) (c₃ : ℝ) (x : E) : Set U :=
  {u ∈ S.inputs | S.clfValue V c₃ x u ≤ 0}

/-- Definition 2.4 with explicit certificates for the quadratic bounds and decay.
The extended real infimum covers unbounded input sets without assuming a minimizer. -/
structure IsCLFWith (V : E → ℝ) (c₁ c₂ c₃ : ℝ) : Prop where
  smooth : ContDiff ℝ 1 V
  c₁_pos : 0 < c₁
  c₂_pos : 0 < c₂
  c₃_pos : 0 < c₃
  lower : ∀ x, c₁ * ‖x‖ ^ 2 ≤ V x
  upper : ∀ x, V x ≤ c₂ * ‖x‖ ^ 2
  inf_nonpos : ∀ x, (⨅ u : S.inputs, (S.clfValue V c₃ x u : EReal)) ≤ 0

/-- Definition 2.4, quantifying over all three constants. -/
def IsCLF (V : E → ℝ) : Prop := ∃ c₁ c₂ c₃, S.IsCLFWith V c₁ c₂ c₃

end SafeAutonomyCBF.ControlAffineSystem
