module

import ILeanSafeAutonomyCBF.EventDriven.SecondOrder
import Examples.DoubleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-! # Two distinct corrections to a scalar second-order expansion -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open Examples.DoubleIntegrator

namespace SecondOrderTests

noncomputable section

abbrev E := ℝ × ℝ

def plant (z : E) (u : ℝ) : E := (z.2, u + 2)
def x (t : ℝ) : E := (t ^ 2, 2 * t)

theorem model_zero (z : E) : field integrator z 0 = (z.2, 0) := by
  rw [field, map_zero, add_zero]
  rfl

/-- The two double integrators start together and hold zero input. Only
the physical plant has the acceleration bias 2. -/
theorem run : IsJointRunOn plant integrator (fun _ ↦ 0) x (fun _ ↦ 0) (Ici 0) := by
  refine ⟨fun _ _ ↦ mem_univ _, ?_, ?_⟩
  · intro t _
    have hd := ((hasDerivAt_id' t).pow 2).prodMk ((hasDerivAt_id' t).const_mul 2)
    change HasDerivWithinAt x (plant (x t) 0) (Ici 0) t
    simpa [x, plant] using! hd.hasDerivWithinAt (s := Ici 0)
  · intro t _
    change HasDerivWithinAt (fun _ ↦ (0 : E)) (field integrator 0 0) (Ici 0) t
    rw [model_zero]
    exact (hasDerivAt_const t (0 : E)).hasDerivWithinAt

theorem error_accel (t : ℝ) :
    HasDerivWithinAt (fun s ↦ errorRate plant integrator (x s) 0 0) (2, 0) (Ici 0) t := by
  have hd := ((hasDerivAt_id' t).const_mul 2).prodMk (hasDerivAt_const t (2 : ℝ))
  simpa [errorRate, model_zero, plant, x] using! hd.hasDerivWithinAt (s := Ici 0)

/-- The Hessian vanishes everywhere. The entire second time derivative
is the first spatial derivative applied to the error acceleration. -/
theorem linear (t : ℝ) (ht : 0 ≤ t) :
    fderiv ℝ (fderiv ℝ (@Prod.fst ℝ ℝ)) (x t) = 0 ∧
      iteratedDerivWithin 2 (Prod.fst ∘ x) (Ici 0) t = 2 := by
  have hgrad : fderiv ℝ (@Prod.fst ℝ ℝ) = fun _ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ :=
    funext fun _ ↦ fderiv_fst
  have hA : DifferentiableAt ℝ (fun z ↦ field integrator z 0) 0 := by
    simp_rw [model_zero]
    exact differentiableAt_snd.prodMk (differentiableAt_const _)
  have hDb : DifferentiableAt ℝ (fderiv ℝ (@Prod.fst ℝ ℝ)) (x t) := by
    rw [hgrad]
    exact differentiableAt_const _
  rw [iteratedDerivWithin_two_on_hold run (uniqueDiffOn_Ici _) ht hA (error_accel t)
    (fun _ _ ↦ differentiableAt_fst) hDb]
  have hzero : field integrator 0 0 = 0 := model_zero 0
  simp [reconstructedAccel, hgrad, hzero]

def sq (z : ℝ) : ℝ := z ^ 2

def G : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
  ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)

theorem sq_grad : fderiv ℝ sq = ⇑G := by
  funext z
  have hd : HasDerivAt sq (2 * z) z := by simpa [sq] using! (hasDerivAt_id' z).pow 2
  rw [hd.hasFDerivAt.fderiv]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [G, mul_comm]

/-- With model and error both t the output is (2t)². Each mixed term
contributes 2, while the two unmixed terms together give only 4. -/
theorem mixed (t : ℝ) (ht : 0 ≤ t) :
    iteratedDerivWithin 2 (fun s ↦ sq (s + s)) (Ici 0) t = 8 ∧
      fderiv ℝ (fderiv ℝ sq) (t + t) 1 1 = 2 := by
  have hv : HasDerivWithinAt (fun _ ↦ (1 : ℝ)) 0 (Ici 0) t :=
    (hasDerivAt_const t 1).hasDerivWithinAt
  have hy (s : ℝ) (_ : s ∈ Ici 0) : HasDerivWithinAt id 1 (Ici 0) s :=
    (hasDerivAt_id s).hasDerivWithinAt
  have hb (s : ℝ) (_ : s ∈ Ici 0) : DifferentiableAt ℝ sq (id s + id s) :=
    differentiableAt_id.pow 2
  have hDb : DifferentiableAt ℝ (fderiv ℝ sq) (id t + id t) := by
    rw [sq_grad]
    exact G.differentiableAt
  have he := iteratedDerivWithin_two_reconstructed (uniqueDiffOn_Ici _) ht hy hy hv hv hb hDb
  rw [reconstructedAccel_expand, sq_grad, G.hasFDerivAt.fderiv] at he
  rw [sq_grad, G.hasFDerivAt.fderiv]
  constructor
  · norm_num [G] at he
    exact he
  · norm_num [G]

end

end SecondOrderTests
