module

public import ILeanSafeAutonomyCBF.Dynamics.LieDerivative
public import ILeanSafeAutonomyCBF.Dynamics.Trajectory
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

set_option linter.style.header false

/-! # Time-dependent outputs and the chain rule along a solution -/

@[expose] public noncomputable section

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiate a time-dependent output in the space-time direction (1, F).
The interpretation as a rate of change requires differentiability of the output. -/
def totalDerivative (F : ℝ × E → E) (b : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  fderiv ℝ b p (1, F p)

/-- The time partial derivative plus the state derivative applied to the velocity. -/
theorem totalDerivative_eq (F : ℝ × E → E) {b : ℝ × E → ℝ} {p : ℝ × E}
    (hb : DifferentiableAt ℝ b p) :
    totalDerivative F b p = fderiv ℝ (fun s ↦ b (s, p.2)) p.1 1 +
      fderiv ℝ (fun z ↦ b (p.1, z)) p.2 (F p) := by
  have ht : fderiv ℝ (fun s ↦ b (s, p.2)) p.1 =
      (fderiv ℝ b p).comp (ContinuousLinearMap.inl ℝ ℝ E) :=
    (hb.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv
  have hx : fderiv ℝ (fun z ↦ b (p.1, z)) p.2 =
      (fderiv ℝ b p).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hb.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  rw [totalDerivative, ht, hx]
  change _ = fderiv ℝ b p (1, 0) + fderiv ℝ b p (0, F p)
  rw [← map_add]
  simp

variable {x : ℝ → E} {T : Set ℝ} {t : ℝ}

/-- Along an existing solution the chain rule uses the derivative within its
time domain, including one-sided derivatives at interval endpoints. -/
theorem IsSolutionOn.hasDerivWithinAt_totalDerivative {F : ℝ × E → E} {b : ℝ × E → ℝ}
    (hx : IsSolutionOn F x T) (ht : t ∈ T) (hb : DifferentiableAt ℝ b (t, x t)) :
    HasDerivWithinAt (fun s ↦ b (s, x s)) (totalDerivative F b (t, x t)) T t :=
  hb.hasFDerivAt.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t T).prodMk (hx t ht))

namespace ControlAffineSystem

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {k : ℝ × E → U} {b : E → ℝ}

/-- A state output has the affine derivative determined by the actual input.
The control itself need not be differentiated. -/
theorem hasDerivWithinAt_output (hx : IsSolutionOn (S.closedLoop k) x T)
    (ht : t ∈ T) (hb : DifferentiableAt ℝ b (x t)) :
    HasDerivWithinAt (b ∘ x) (S.lieF b (x t) + S.lieG b (x t) (k (t, x t))) T t := by
  have h := hb.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
  rw [closedLoop, map_add] at h
  exact h

end ControlAffineSystem

end SafeAutonomyCBF
