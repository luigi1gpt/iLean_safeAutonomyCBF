module

public import ILeanSafeAutonomyCBF.Dynamics.ModelMatching
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option linter.style.header false

/-!
# Tracking error on one execution segment (7.2)–(7.6)

The physical state is `x`, the model state is `y`. A model reset starts a new
segment. Endpoint derivatives here are always taken from inside the chosen segment.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y e : ℝ → E} {b : E → ℝ} {T : Set ℝ} {t : ℝ}

/-- The measured state minus the state integrated by the model, as in (7.2). -/
def stateError (x y : ℝ → E) (t : ℝ) : E := x t - y t

omit [NormedSpace ℝ E] in
/-- Reconstructing the state also recovers any output in (7.3). -/
theorem add_stateError (x y : ℝ → E) (t : ℝ) : y t + stateError x y t = x t :=
  add_sub_cancel _ _

/-- In (7.4) both derivatives of the output are evaluated at the *sum*.
The two directions are the model velocity and the error velocity. -/
theorem hasDerivWithinAt_reconstructed {v w : E}
    (hy : HasDerivWithinAt y v T t) (he : HasDerivWithinAt e w T t)
    (hb : DifferentiableAt ℝ b (y t + e t)) :
    HasDerivWithinAt (fun s ↦ b (y s + e s))
      (fderiv ℝ b (y t + e t) v + fderiv ℝ b (y t + e t) w) T t := by
  rw [← map_add]
  exact hb.hasFDerivAt.comp_hasDerivWithinAt t (hy.add he)

variable [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : E → U → E} {A : ControlAffineSystem E U} {u : ℝ → U}

/-- The instantaneous velocity difference under one common input. -/
def errorRate (F : E → U → E) (A : ControlAffineSystem E U) (z y : E) (v : U) : E :=
  F z v - field A y v

/-- The velocity difference differentiates the error on any given joint run. -/
theorem hasDerivWithinAt_stateError (run : IsJointRunOn F A u x y T) (ht : t ∈ T) :
    HasDerivWithinAt (stateError x y) (errorRate F A (x t) (y t) (u t)) T t :=
  (run.plant t ht).sub (run.model t ht)

/-- A unique time derivative identifies the measured error rate. -/
theorem derivWithin_stateError (run : IsJointRunOn F A u x y T)
    (hT : UniqueDiffOn ℝ T) (ht : t ∈ T) :
    derivWithin (stateError x y) T t = errorRate F A (x t) (y t) (u t) :=
  (hasDerivWithinAt_stateError run ht).derivWithin (hT t ht)

/-- The four terms of (7.6) at model state `y`, error `e`, error derivative
`de` and input `v`. Evaluating the drift and gain at `y + e` would change the model. -/
def modelCBFValue (A : ControlAffineSystem E U) (b : E → ℝ) (α : ℝ → ℝ)
    (y e de : E) (v : U) : ℝ :=
  fderiv ℝ b (y + e) (A.f y) + fderiv ℝ b (y + e) (A.g y v) +
    fderiv ℝ b (y + e) de + α (b (y + e))

/-- The expansion using the actual error rate agrees with the plant's
instantaneous expression. This identity alone makes no claim of differentiability. -/
theorem modelCBFValue_errorRate (F : E → U → E) (A : ControlAffineSystem E U)
    (b : E → ℝ) (α : ℝ → ℝ) (z y : E) (v : U) :
    modelCBFValue A b α y (z - y) (errorRate F A z y v) v = rate F b z v + α (b z) := by
  unfold modelCBFValue errorRate rate field
  rw [add_sub_cancel, ← map_add, ← map_add, add_sub_cancel]

/-- Equivalence of (7.5) and (7.6) on a given joint run at a differentiable
plant output. This does not transfer a model-only safety certificate. -/
theorem cbf_iff_modelCBFValue (α : ℝ → ℝ) (run : IsJointRunOn F A u x y T)
    (hT : UniqueDiffOn ℝ T) (ht : t ∈ T) (hb : DifferentiableAt ℝ b (x t)) :
    0 ≤ derivWithin (b ∘ x) T t + α (b (x t)) ↔
      0 ≤ modelCBFValue A b α (y t) (stateError x y t) (derivWithin (stateError x y) T t)
        (u t) := by
  rw [derivWithin_stateError run hT ht, stateError, modelCBFValue_errorRate]
  rw [(hb.hasFDerivAt.comp_hasDerivWithinAt t (run.plant t ht)).derivWithin (hT t ht)]
  rfl

end SafeAutonomyCBF.EventDriven
