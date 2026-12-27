module

public import ILeanSafeAutonomyCBF.EventDriven.Error
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option linter.style.header false

/-!
# The second derivative in (7.21)

All spatial derivatives below are evaluated at the reconstructed state.
The two mixed terms are kept in their original order. Time derivatives
are taken within the same segment, including at a switch.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order expression for model and error positions `y,e`, velocities
`v,w` and accelerations `a,c`. The error acceleration multiplies the first
spatial derivative of the output. -/
def reconstructedAccel (b : E → ℝ) (y e v w a c : E) : ℝ :=
  fderiv ℝ b (y + e) (a + c) +
    fderiv ℝ (fderiv ℝ b) (y + e) (v + w) (v + w)

/-- The terms with only model directions, the error acceleration and the
three remaining second derivative terms. No symmetry assumption is used. -/
theorem reconstructedAccel_expand (b : E → ℝ) (y e v w a c : E) :
    reconstructedAccel b y e v w a c =
      (fderiv ℝ b (y + e) a + fderiv ℝ (fderiv ℝ b) (y + e) v v) +
      fderiv ℝ b (y + e) c +
      fderiv ℝ (fderiv ℝ b) (y + e) v w +
      fderiv ℝ (fderiv ℝ b) (y + e) w v +
      fderiv ℝ (fderiv ℝ b) (y + e) w w := by
  simp only [reconstructedAccel, map_add, add_apply]
  ac_rfl

variable {b : E → ℝ} {x y e v w : ℝ → E} {a c : E} {T : Set ℝ} {t : ℝ}

/-- Differentiate the reconstructed rate using the chain and product rules. -/
theorem hasDerivWithinAt_reconstructed_rate
    (hy : HasDerivWithinAt y (v t) T t) (he : HasDerivWithinAt e (w t) T t)
    (hv : HasDerivWithinAt v a T t) (hw : HasDerivWithinAt w c T t)
    (hDb : DifferentiableAt ℝ (fderiv ℝ b) (y t + e t)) :
    HasDerivWithinAt (fun s ↦ fderiv ℝ b (y s + e s) (v s + w s))
      (reconstructedAccel b (y t) (e t) (v t) (w t) a c) T t := by
  rw [reconstructedAccel, add_comm]
  exact (hDb.hasFDerivAt.comp_hasDerivWithinAt t (hy.add he)).clm_apply (hv.add hw)

/-- Actual second derivative of the output, with all derivatives taken
within the same set. Only the two acceleration witnesses are local at `t`. -/
theorem iteratedDerivWithin_two_reconstructed (hT : UniqueDiffOn ℝ T) (ht : t ∈ T)
    (hy : ∀ s ∈ T, HasDerivWithinAt y (v s) T s)
    (he : ∀ s ∈ T, HasDerivWithinAt e (w s) T s)
    (hv : HasDerivWithinAt v a T t) (hw : HasDerivWithinAt w c T t)
    (hb : ∀ s ∈ T, DifferentiableAt ℝ b (y s + e s))
    (hDb : DifferentiableAt ℝ (fderiv ℝ b) (y t + e t)) :
    iteratedDerivWithin 2 (fun s ↦ b (y s + e s)) T t =
      reconstructedAccel b (y t) (e t) (v t) (w t) a c := by
  have hfirst : EqOn (derivWithin (fun s ↦ b (y s + e s)) T)
      (fun s ↦ fderiv ℝ b (y s + e s) (v s + w s)) T := by
    intro s hs
    simp only [map_add]
    exact (hasDerivWithinAt_reconstructed (hy s hs) (he s hs) (hb s hs)).derivWithin (hT s hs)
  rw [show 2 = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr hfirst (hfirst ht)]
  exact (hasDerivWithinAt_reconstructed_rate (hy t ht) (he t ht) hv hw hDb).derivWithin (hT t ht)

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : E → U → E} {A : ControlAffineSystem E U} {u : U}

/-- On a joint hold the model acceleration is the derivative of its fixed-input
field along itself. The remaining acceleration is the derivative of the actual
velocity error. The model field is differentiated at `y t`, the output at `x t`. -/
theorem iteratedDerivWithin_two_on_hold (run : IsJointRunOn F A (fun _ ↦ u) x y T)
    (hT : UniqueDiffOn ℝ T) (ht : t ∈ T)
    (hA : DifferentiableAt ℝ (fun z ↦ field A z u) (y t))
    (hw : HasDerivWithinAt (fun s ↦ errorRate F A (x s) (y s) u) c T t)
    (hb : ∀ s ∈ T, DifferentiableAt ℝ b (x s))
    (hDb : DifferentiableAt ℝ (fderiv ℝ b) (x t)) :
    iteratedDerivWithin 2 (b ∘ x) T t =
      reconstructedAccel b (y t) (stateError x y t)
        (field A (y t) u) (errorRate F A (x t) (y t) u)
        (fderiv ℝ (fun z ↦ field A z u) (y t) (field A (y t) u)) c := by
  have hm (s) (hs : s ∈ T) : HasDerivWithinAt y (field A (y s) u) T s := run.model s hs
  have h := iteratedDerivWithin_two_reconstructed (b := b) (v := fun s ↦ field A (y s) u)
    (w := fun s ↦ errorRate F A (x s) (y s) u) hT ht hm
    (fun _ hs ↦ hasDerivWithinAt_stateError run hs)
    (hA.hasFDerivAt.comp_hasDerivWithinAt t (hm t ht)) hw
    (fun s hs ↦ by rw [add_stateError]; exact hb s hs) (by rw [add_stateError]; exact hDb)
  simpa only [add_stateError, Function.comp_def] using h

end SafeAutonomyCBF.EventDriven
