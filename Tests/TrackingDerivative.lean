module

import ILeanSafeAutonomyCBF.OptimalControl.TrackingDerivative
import ILeanSafeAutonomyCBF.Dynamics.RelativeDegree
import ILeanSafeAutonomyCBF.OptimalControl.FeedbackReference
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-! # Exercise the two partial derivatives and cancellation in (8.21) -/

open Set SafeAutonomyCBF SafeAutonomyCBF.MovingTarget

namespace TrackingDerivativeTests

noncomputable section

abbrev State := ℝ × ℝ

def first := ContinuousLinearMap.fst ℝ ℝ ℝ

def plant : ControlAffineSystem State ℝ where
  f := fun _ ↦ 0
  g := fun _ ↦ (ContinuousLinearMap.id ℝ ℝ).prod (-ContinuousLinearMap.id ℝ ℝ)
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem degree : plant.HasRelativeDegreeOn Prod.fst univ 1 := by
  refine ControlAffineSystem.hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun _ _ ↦ differentiableAt_fst, ?_⟩
  intro z _ h
  have he := DFunLike.congr_fun h 1
  simp [ControlAffineSystem.lieG, (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fderiv, plant] at he

/-- With the constant plan (1,1) and weight one, the reference for the first
component is exp(1 - x₂). The physical gain sends u to (u,-u). -/
def target (q : ℝ × State) := Real.exp (1 - q.2.2)
def atStart : ℝ × State := (0, 2, 1)

theorem jet : HasFDerivAt target
    (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ State))) atStart := by
  have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := atStart.2)).comp atStart
    (hasFDerivAt_snd (𝕜 := ℝ) (p := atStart))).const_sub 1
  simpa [target, Function.comp_def, atStart] using! h.exp

/-- The error is nonzero, yet the control disappears from its derivative. -/
theorem cancellation :
    plant.HasRelativeDegreeOn Prod.fst univ 1 ∧
    error first target atStart = 1 ∧ inputRow plant first target atStart = 0 := by
  refine ⟨degree, by norm_num [error, first, atStart, target], ?_⟩
  by_contra h
  apply (inputRow_ne_zero_iff plant first target atStart).mp h
  apply ContinuousLinearMap.ext
  intro u
  simp [first, jet.fderiv, plant]

theorem nominal_zero (u : ℝ) : nominal plant first target atStart u = 0 := by
  rw [nominal_affine, cancellation.2.2]
  simp [nominal, plant, jet.fderiv, first]

theorem noise (w : State) : perturbation first target atStart w = w.1 + w.2 ∧
    |w.1 + w.2| ≤ ‖stateRow first target atStart‖ * ‖w‖ := by
  have h : perturbation first target atStart w = w.1 + w.2 := by
    rw [perturbation_eq]
    simp [stateRow, first, jet.fderiv]
  exact ⟨h, h ▸ perturbation_le first target atStart w⟩

def path (t : ℝ) : State := (2, 1 + t)

theorem disturbed : IsSolutionOn (fun q : ℝ × State ↦
    plant.f q.2 + plant.g q.2 0 + ((0, 1) : State)) path (Icc 0 1) := by
  intro s _
  simpa [path, plant] using!
    ((hasDerivAt_const s (2 : ℝ)).prodMk ((hasDerivAt_id' s).const_add 1)).hasDerivWithinAt
      (s := Icc 0 1)

/-- Noise in the second coordinate makes the error grow at the initial
endpoint even though the nominal derivative vanishes. -/
theorem initial_error_rate :
    HasDerivWithinAt (fun s ↦ error first target (s, path s)) 1 (Icc 0 1) 0 ∧
    HasDerivWithinAt (fun s ↦ error first target (s, path s) ^ 2) 2 (Icc 0 1) 0 := by
  have h0 : (0, path 0) = atStart := by simp [path, atStart]
  have hs : DifferentiableAt ℝ target (0, path 0) := h0.symm ▸ jet.differentiableAt
  have d := along (S := plant) (ℓ := first) (u := fun _ ↦ 0) (w := fun _ ↦ (0, 1))
    disturbed (left_mem_Icc.mpr zero_le_one) hs
  have d₂ := along_sq (S := plant) (ℓ := first) (u := fun _ ↦ 0) (w := fun _ ↦ (0, 1))
    disturbed (left_mem_Icc.mpr zero_le_one) hs
  norm_num [h0, nominal_zero, (noise _).1, cancellation.2.1] at d d₂
  exact ⟨d, d₂⟩

/-- For z(t) = −t and F(z,x) = z+x the reference rate is −1+d. -/
theorem sum_rate (t x d : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ -q.1 + q.2) (t, x) (1, d) = -1 + d := by
  have hf := (hasFDerivAt_fst (𝕜 := ℝ) (p := (-t, x))).add
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (-t, x)))
  exact ((feedback_rate (hasDerivAt_id' t).neg hf.differentiableAt).2 d).trans
    (by simp only [Pi.neg_apply, hf.fderiv]; rfl)

/-- Both partial derivatives matter, even when the output and the reference
have identical state dependence. -/
theorem sum_nominal (S : ControlAffineSystem ℝ ℝ) (p : ℝ × ℝ) (u : ℝ) :
    nominal S (ContinuousLinearMap.id ℝ ℝ) (fun q ↦ q.1 + q.2) p u = -1 := by
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 + q.2) p :=
    differentiableAt_fst.add differentiableAt_snd
  rw [nominal_partials S _ u hd]
  have ht : HasFDerivAt (fun s : ℝ ↦ s + p.2) (ContinuousLinearMap.id ℝ ℝ) p.1 :=
    (hasFDerivAt_id p.1).add_const p.2
  have hx : HasFDerivAt (fun z : ℝ ↦ p.1 + z) (ContinuousLinearMap.id ℝ ℝ) p.2 :=
    (hasFDerivAt_id p.2).const_add p.1
  rw [ht.fderiv, hx.fderiv]
  simp

/-- The target used in the cancellation test is literally (8.21). -/
theorem target_formula (q : ℝ × State) :
    target q = FeedbackReference.expState ({false, true} : Finset Bool) false
      (fun _ ↦ 1) (fun _ ↦ 1) (fun i ↦ if i then q.2.2 else q.2.1) := by
  simp [target, FeedbackReference.expState, FeedbackReference.expControl,
    FeedbackReference.logGain]

def second : ℝ →L[ℝ] State :=
  (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)

/-- At every point the input changes at least one component, but no single
coordinate has relative degree one on the whole state space. -/
def varying : ControlAffineSystem State ℝ where
  f _ := 0
  g z := z.1 • plant.g 0 + second
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := by
    have h : ContDiff ℝ 1 (fun z : State ↦ z.1 • plant.g 0 + second) :=
      (contDiff_fst.smul contDiff_const).add contDiff_const
    exact h.locallyLipschitz

theorem varying_rows (z : State) (u : ℝ) :
    varying.lieG Prod.fst z u = z.1 * u ∧
    varying.lieG Prod.snd z u = z.1 * (-u) + u := by
  simp [ControlAffineSystem.lieG, varying, second, plant,
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fderiv,
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).fderiv]

theorem no_fixed_coordinate :
    (∀ z, varying.lieG Prod.fst z ≠ 0 ∨ varying.lieG Prod.snd z ≠ 0) ∧
    ¬ varying.HasRelativeDegreeOn Prod.fst univ 1 ∧
    ¬ varying.HasRelativeDegreeOn Prod.snd univ 1 := by
  refine ⟨fun z ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hz : z.1 = 0
    · right
      intro h
      have e := (varying_rows z 1).2
      simp [hz, h] at e
    · left
      intro h
      have e := (varying_rows z 1).1
      exact hz (by simpa [h] using e.symm)
  · apply (ControlAffineSystem.hasRelativeDegreeOn_one_iff.mp h).2.2 (0, 0) (mem_univ _)
    apply ContinuousLinearMap.ext
    intro u
    simpa using (varying_rows (0, 0) u).1
  · apply (ControlAffineSystem.hasRelativeDegreeOn_one_iff.mp h).2.2 (1, 0) (mem_univ _)
    apply ContinuousLinearMap.ext
    intro u
    simpa using (varying_rows (1, 0) u).2

end

end TrackingDerivativeTests
