module

public import ILeanSafeAutonomyCBF.Dynamics.TotalDerivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Tracking a moving output in the disturbed plant (8.7), (8.20)–(8.23)

The reference is evaluated on the actual state. Its state derivative changes
the coefficients of both the physical input and the disturbance. Interpret
the derivative formulas only where the reference is differentiable.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.MovingTarget

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (S : ControlAffineSystem E U)
  (ℓ : E →L[ℝ] ℝ) (R : ℝ × E → ℝ) (p : ℝ × E)

/-- The selected component minus its scalar, possibly feedback-dependent reference. -/
def error : ℝ := ℓ p.2 - R p

/-- Nominal time derivative of the error, including the reference motion. -/
def nominal (u : U) : ℝ :=
  ℓ (S.f p.2 + S.g p.2 u) - fderiv ℝ R p (1, S.f p.2 + S.g p.2 u)

/-- Contribution from the disturbance in the physical dynamics. -/
def perturbation (w : E) : ℝ := ℓ w - fderiv ℝ R p (0, w)

/-- Effective sensitivity of the error to changes of the actual state. -/
def stateRow : E →L[ℝ] ℝ := ℓ - (fderiv ℝ R p).comp (ContinuousLinearMap.inr ℝ ℝ E)

/-- Input coefficient of the tracking error at a differentiability point. -/
def inputRow : U →L[ℝ] ℝ := (stateRow ℓ R p).comp (S.g p.2)

theorem perturbation_eq (w : E) : perturbation ℓ R p w = stateRow ℓ R p w := rfl

/-- The operator norm acts on the entire actual-state sensitivity. -/
theorem perturbation_le (w : E) :
    |perturbation ℓ R p w| ≤ ‖stateRow ℓ R p‖ * ‖w‖ := by
  rw [perturbation_eq, ← Real.norm_eq_abs]
  exact (stateRow ℓ R p).le_opNorm w

theorem nominal_affine (u : U) :
    nominal S ℓ R p u = nominal S ℓ R p 0 + inputRow S ℓ R p u := by
  have hs : ((1, S.f p.2 + S.g p.2 u) : ℝ × E) = (1, S.f p.2) + (0, S.g p.2 u) := by
    simp
  unfold nominal
  rw [map_zero, add_zero, hs, map_add, map_add]
  change _ = _ + perturbation ℓ R p (S.g p.2 u)
  unfold perturbation
  ring

/-- A nonzero direct input row can cancel exactly against the feedback reference. -/
theorem inputRow_ne_zero_iff :
    inputRow S ℓ R p ≠ 0 ↔ ℓ.comp (S.g p.2) ≠
      ((fderiv ℝ R p).comp (ContinuousLinearMap.inr ℝ ℝ E)).comp (S.g p.2) := by
  change ℓ.comp (S.g p.2) -
    ((fderiv ℝ R p).comp (ContinuousLinearMap.inr ℝ ℝ E)).comp (S.g p.2) ≠ 0 ↔ _
  exact sub_ne_zero

variable {R p}

/-- Separate time and state partials in the nominal error rate. -/
theorem nominal_partials (u : U) (hr : DifferentiableAt ℝ R p) :
    nominal S ℓ R p u = ℓ (S.f p.2 + S.g p.2 u) -
      (fderiv ℝ (fun s ↦ R (s, p.2)) p.1 1 +
       fderiv ℝ (fun z ↦ R (p.1, z)) p.2 (S.f p.2 + S.g p.2 u)) :=
  congrArg (ℓ (S.f p.2 + S.g p.2 u) - ·)
    (totalDerivative_eq (fun _ ↦ S.f p.2 + S.g p.2 u) hr)

/-- The reference (8.20) depends on a differentiable plan and on the actual state.
Its derivative applies the differential of the feedback map to both velocities. -/
theorem feedback_rate {z : ℝ → E} {F : E × E → ℝ} {t : ℝ} {x v : E}
    (hz : HasDerivAt z v t) (hf : DifferentiableAt ℝ F (z t, x)) :
    let R := fun q : ℝ × E ↦ F (z q.1, q.2)
    DifferentiableAt ℝ R (t, x) ∧
      ∀ d : E, fderiv ℝ R (t, x) (1, d) = fderiv ℝ F (z t, x) (v, d) := by
  have h := (hz.hasFDerivAt.comp (t, x) (hasFDerivAt_fst (𝕜 := ℝ))).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, x)))
  have h' := hf.hasFDerivAt.comp (t, x) h
  refine ⟨h'.differentiableAt, fun d ↦ ?_⟩
  simpa [Function.comp_def] using
    congrArg (fun L : ℝ × E →L[ℝ] ℝ ↦ L (1, d)) h'.fderiv

variable {S ℓ} {x : ℝ → E} {u : ℝ → U} {w : ℝ → E} {T : Set ℝ} {t : ℝ}

/-- Chain rule along the actual disturbed solution, including one-sided endpoints. -/
theorem along (hx : IsSolutionOn (fun q ↦ S.f q.2 + S.g q.2 (u q.1) + w q.1) x T)
    (ht : t ∈ T) (hr : DifferentiableAt ℝ R (t, x t)) :
    HasDerivWithinAt (fun s ↦ error ℓ R (s, x s))
      (nominal S ℓ R (t, x t) (u t) + perturbation ℓ R (t, x t) (w t)) T t := by
  have h := (ℓ.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)).sub
    (hx.hasDerivWithinAt_totalDerivative ht hr)
  let v := S.f (x t) + S.g (x t) (u t)
  change HasDerivWithinAt (fun s ↦ error ℓ R (s, x s))
    (ℓ (v + w t) - fderiv ℝ R (t, x t) (1, v + w t)) T t at h
  have hs : ((1, v + w t) : ℝ × E) = (1, v) + (0, w t) := by simp
  rw [hs, map_add ℓ v, map_add (fderiv ℝ R (t, x t)), add_sub_add_comm] at h
  exact h

/-- Full energy derivative for the CLF used in (8.23). -/
theorem along_sq (hx : IsSolutionOn (fun q ↦ S.f q.2 + S.g q.2 (u q.1) + w q.1) x T)
    (ht : t ∈ T) (hr : DifferentiableAt ℝ R (t, x t)) :
    HasDerivWithinAt (fun s ↦ error ℓ R (s, x s) ^ 2)
      (2 * error ℓ R (t, x t) * (nominal S ℓ R (t, x t) (u t) +
        perturbation ℓ R (t, x t) (w t))) T t := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    using! (along (ℓ := ℓ) hx ht hr).pow 2

end SafeAutonomyCBF.MovingTarget
