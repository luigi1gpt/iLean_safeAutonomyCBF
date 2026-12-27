module

import ILeanSafeAutonomyCBF.EventDriven.Error
import Examples.UnknownPlant
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-! # The cubic-input plant and its affine model under a common command of two -/

open Set SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open Examples.DoubleIntegrator Examples.UnknownPlant

namespace ModelErrorTests

noncomputable section

def path (a t : ℝ) : ℝ × ℝ := (a * t * t / 2, a * t)

private theorem motion (a t : ℝ) :
    HasDerivWithinAt (path a) (a * t, a) (Ici 0) t := by
  have hv : HasDerivAt (fun s ↦ a * s) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  have hp : HasDerivAt (fun s ↦ a * s * s / 2) (a * t) t := by
    simpa only [Pi.mul_apply, mul_one, add_div, add_halves] using
      (hv.mul (hasDerivAt_id' t)).div_const 2
  apply HasDerivAt.hasDerivWithinAt
  unfold path
  simpa using (hp.hasFDerivAt.prodMk hv.hasFDerivAt).hasDerivAt

/-- The true acceleration is eight and the affine model's acceleration is two. -/
theorem joint : IsJointRunOn plant integrator (fun _ ↦ 2) (path 8) (path 2) (Ici 0) := by
  refine ⟨fun _ _ ↦ mem_univ _, ?_, ?_⟩
  · intro t _
    change HasDerivWithinAt (path 8) (8 * t, (2 : ℝ) ^ 3) (Ici 0) t
    norm_num
    exact motion 8 t
  · intro t _
    change HasDerivWithinAt (path 2) ((2 * t, 0) + (0, 2)) (Ici 0) t
    simpa using motion 2 t

/-- Check the one-sided derivative at the initial instant as well. -/
theorem discrepancy {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (stateError (path 8) (path 2)) (Ici 0) t = (8 * t - 2 * t, 6) := by
  rw [derivWithin_stateError joint (uniqueDiffOn_Ici 0) ht]
  change (8 * t, (2 : ℝ) ^ 3) - ((2 * t, 0) + (0, 2)) = _
  ext <;> norm_num

/-- The chain rule includes the missing six units of acceleration. -/
theorem reconstructed_velocity {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (Prod.snd ∘ path 8) 8 (Ici 0) t := by
  have h := hasDerivWithinAt_reconstructed (motion 2 t) (hasDerivWithinAt_stateError joint ht)
    (b := Prod.snd) differentiableAt_snd
  have he := discrepancy ht
  rw [derivWithin_stateError joint (uniqueDiffOn_Ici 0) ht] at he
  simp only [add_stateError, he, fderiv_snd] at h
  norm_num at h
  exact h

/-- On the first-order output the four-term row correctly recovers the
plant inequality at all times, including the right derivative at zero. -/
theorem velocity_cbf {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ derivWithin (Prod.snd ∘ path 8) (Ici 0) t + (path 8 t).2 := by
  have hb : DifferentiableAt ℝ Prod.snd (path 8 t) :=
    first_order.1.smooth 0 zero_lt_one _ (mem_univ _)
  apply (cbf_iff_modelCBFValue id joint (uniqueDiffOn_Ici 0) ht hb).mpr
  rw [derivWithin_stateError joint (uniqueDiffOn_Ici 0) ht, stateError, modelCBFValue_errorRate,
    velocity_rate]
  exact add_nonneg (by norm_num) (mul_nonneg (by norm_num) ht)

/-- For the square of velocity, evaluating the derivative at the physical
velocity eight gives 128. The identity comparison term adds a further 64. -/
theorem nonlinear_row :
    modelCBFValue integrator (fun z ↦ z.2 * z.2) id (path 2 1)
      (stateError (path 8) (path 2) 1) (derivWithin (stateError (path 8) (path 2)) (Ici 0) 1)
      2 = 192 := by
  have ht : (1 : ℝ) ∈ Ici 0 := zero_le_one
  let b := fun z : ℝ × ℝ ↦ z.2 * z.2
  have hb : DifferentiableAt ℝ b (path 8 1) := differentiableAt_snd.mul differentiableAt_snd
  have h := hb.hasFDerivAt.comp_hasDerivWithinAt 1 (joint.plant 1 ht)
  have hv := reconstructed_velocity (t := 1) zero_le_one
  have hd : rate plant b (path 8 1) 2 = 128 := by
    have he := (h.derivWithin (uniqueDiffOn_Ici 0 1 ht)).symm.trans
      ((hv.mul hv).derivWithin (uniqueDiffOn_Ici 0 1 ht))
    change rate plant b (path 8 1) 2 = 8 * (8 * 1) + 8 * 1 * 8 at he
    norm_num at he
    exact he
  rw [derivWithin_stateError joint (uniqueDiffOn_Ici 0) ht, stateError, modelCBFValue_errorRate]
  change rate plant b (path 8 1) 2 + b (path 8 1) = _
  rw [hd]
  norm_num [b, path]

end

end ModelErrorTests
