module

public import ILeanSafeAutonomyCBF.Dynamics.RelativeDegree
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Relative degree of the double integrator

For position x and velocity v the system is x' = v, v' = u.
The input first appears in the second derivative of position and in
the first derivative of velocity, for every state in the plane.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Examples.DoubleIntegrator

@[expose] public noncomputable section

/-- Double integrator with unrestricted scalar acceleration. -/
def integrator : ControlAffineSystem (ℝ × ℝ) ℝ where
  f := fun z ↦ (z.2, 0)
  g := fun _ ↦ ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.prod_snd.prodMk (LipschitzWith.const _)).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem lieF_position : integrator.lieF Prod.fst = Prod.snd := by
  funext z
  rw [lieF, fderiv_fst]
  rfl

theorem lieG_position (z : ℝ × ℝ) : integrator.lieG Prod.fst z = 0 := by
  rw [lieG, fderiv_fst]
  rfl

theorem lieF_velocity : integrator.lieF Prod.snd = 0 := by
  funext z
  rw [lieF, fderiv_snd]
  rfl

theorem lieG_velocity (z : ℝ × ℝ) :
    integrator.lieG Prod.snd z = ContinuousLinearMap.id ℝ ℝ := by
  rw [lieG, fderiv_snd]
  rfl

private theorem lieG_velocity_ne (z : ℝ × ℝ) : integrator.lieG Prod.snd z ≠ 0 := by
  rw [lieG_velocity]
  intro h
  exact one_ne_zero (DFunLike.congr_fun h 1)

/-- Velocity has a nonzero input row already at the first differentiation. -/
theorem velocity_degree : integrator.HasRelativeDegreeOn Prod.snd univ 1 :=
  hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun _ _ ↦ differentiableAt_snd, fun z _ ↦ lieG_velocity_ne z⟩

/-- The first derivative of position is velocity, and only its derivative sees u. -/
theorem position_degree : integrator.HasRelativeDegreeOn Prod.fst univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst
    · change DifferentiableAt ℝ (integrator.lieF Prod.fst) z
      rw [lieF_position]
      exact differentiableAt_snd
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    exact lieG_position z
  · intro z _
    change integrator.lieG (integrator.lieF Prod.fst) z ≠ 0
    rw [lieF_position]
    exact lieG_velocity_ne z

/-- On any solution, the actual first and second time derivatives of position
are velocity and the applied acceleration. No derivative of the controller is used. -/
theorem position_derivatives {k : ℝ × (ℝ × ℝ) → ℝ} {x : ℝ → ℝ × ℝ} {T : Set ℝ} {t : ℝ}
    (hx : IsSolutionOn (integrator.closedLoop k) x T) (hT : UniqueDiffOn ℝ T) (ht : t ∈ T) :
    iteratedDerivWithin 1 (Prod.fst ∘ x) T t = (x t).2 ∧
      iteratedDerivWithin 2 (Prod.fst ∘ x) T t = k (t, x t) := by
  have hD : MapsTo x T univ := fun _ _ ↦ mem_univ _
  constructor
  · have h := position_degree.iteratedDerivWithin_eq hx hD hT (show 1 < 2 by decide)
    exact (h ht).trans (congrFun lieF_position (x t))
  · rw [position_degree.iteratedDerivWithin_leading hx hD hT ht]
    change integrator.lieF (integrator.lieF Prod.fst) (x t) +
      integrator.lieG (integrator.lieF Prod.fst) (x t) (k (t, x t)) = _
    rw [lieF_position, lieF_velocity, lieG_velocity]
    exact zero_add _

end

end Examples.DoubleIntegrator
