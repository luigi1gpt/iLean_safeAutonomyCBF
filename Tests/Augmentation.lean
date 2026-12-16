module

import ILeanSafeAutonomyCBF.Dynamics.Augmentation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum

/-! # Independent checks of the dynamic extensions (3.15) and (3.21) -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace AugmentationTests

noncomputable section

def plant : ControlAffineSystem (ℝ × ℝ) (ℝ × ℝ) where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ _
  inputs := Icc 0 1 ×ˢ Icc 0 2
  closed_inputs := isClosed_Icc.prod isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def actuator : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ _
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def direct := ContinuousLinearMap.inl ℝ ℝ ℝ
def integral := ContinuousLinearMap.inr ℝ ℝ ℝ
def joint := plant.augment actuator direct integral (Icc 0 1) isClosed_Icc
def controller (_ : ℝ × ((ℝ × ℝ) × ℝ)) : ℝ × ℝ := (1, 2)
def curve (t : ℝ) : (ℝ × ℝ) × ℝ := ((t, t * t), t + t)

/-- The second input is integrated, the first acts directly. -/
theorem joint_solution : IsSolution (joint.closedLoop controller) curve := by
  intro t _
  have h := hasDerivAt_id' t
  simpa [curve, joint, plant, actuator, controller, closedLoop, augment, direct, integral,
    one_add_one_eq_two] using!
    ((h.prodMk (h.mul h)).prodMk (h.add h)).hasDerivWithinAt (s := Ici 0)

theorem component_solutions :
    IsSolution (plant.closedLoop (liftedInput direct integral controller curve))
      (fun t ↦ (t, t * t)) ∧
    IsSolution (actuator.closedLoop (auxFeedback controller curve)) (fun t ↦ t + t) :=
  ⟨solutionOn_augment_fst (S := plant) (A := actuator) (Un := Icc 0 1)
      (hUn := isClosed_Icc) (k := controller) (y := curve) joint_solution,
    solutionOn_augment_snd (S := plant) (A := actuator) (R := direct) (J := integral)
      (Un := Icc 0 1) (hUn := isClosed_Icc) (k := controller) (y := curve) joint_solution⟩

theorem recombine (n : ℝ) (hn : n ∈ Icc (0 : ℝ) 1) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 2) :
    direct n + integral z ∈ plant.inputs := by
  simp [plant, direct, integral, hn.1, hn.2, hz.1, hz.2]

theorem admissible_on_unit_interval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    liftedInput direct integral controller curve (t, (curve t).1) ∈ plant.inputs := by
  refine liftedInput_mem recombine (right_mem_Icc.mpr zero_le_one) ?_
  exact ⟨add_nonneg ht.1 ht.1, (add_le_add ht.2 ht.2).trans_eq one_add_one_eq_two⟩

/-- Direct and auxiliary inputs remain admissible after the integrated
state has exceeded the original bound. -/
theorem bound_needs_state :
    controller (2, curve 2) ∈ joint.inputs ∧
    liftedInput direct integral controller curve (2, (curve 2).1) ∉ plant.inputs := by
  norm_num [controller, joint, augment, actuator, plant, liftedInput, direct, integral, curve]

def nonlinear (p : ℝ × ℝ) : ℝ := p.2 * p.2 + p.2 * p.2 + p.2 * p.2

theorem nonlinear_lip : LocallyLipschitz nonlinear := by
  have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2 * p.2) := contDiff_snd.mul contDiff_snd
  exact ((hm.add hm).add hm).locallyLipschitz

def cubic (t : ℝ) : ℝ × ℝ := (t * t * t, t)

/-- The plant x' = 3u² is nonlinear in u. Adding u' = 1 makes a
control-affine system with the explicit solution (t³,t). -/
theorem nonlinear_solution :
    IsSolution ((augmentNonAffine nonlinear nonlinear_lip actuator).closedLoop (fun _ ↦ 1))
      cubic := by
  intro t _
  have h := hasDerivAt_id' t
  simpa [cubic, closedLoop, augmentNonAffine, nonlinear, actuator, add_mul] using!
    (((h.mul h).mul h).prodMk h).hasDerivWithinAt (s := Ici 0)

theorem nonlinear_projection :
    IsSolution (fun p : ℝ × ℝ ↦ nonlinear (p.2, p.1)) (fun t ↦ t * t * t) :=
  (solutionOn_augmentNonAffine_iff.mp nonlinear_solution).1

end

end AugmentationTests
