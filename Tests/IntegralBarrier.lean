module

import Examples.IntegralBarrier
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A mixed-order witness for Definition 3.5 and Theorem 3.3 -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.IntegralBarrier

namespace IntegralBarrierChecks

noncomputable section

def dirs : Unit ⊕ Unit → Plane := Sum.elim (fun _ ↦ (1,0)) (fun _ ↦ (0,1))
def orders : Unit ⊕ Unit → ℕ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)

theorem channels : plant.HasRelativeDegreeSetOn Prod.fst univ dirs orders := by
  have hf : plant.lieF Prod.fst = Prod.snd := by
    funext z
    rw [lieF, fderiv_fst]
    rfl
  rintro (j | j)
  · change plant.HasChannelDegreeOn Prod.fst univ (1,0) 2
    refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
    · intro i hi z _
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact differentiableAt_fst
      · change DifferentiableAt ℝ (plant.lieF Prod.fst) z
        rw [hf]
        exact differentiableAt_snd
    · intro i hi z _
      obtain rfl : i = 0 := by omega
      rw [iteratedLieF_zero, lieG, fderiv_fst]
      rfl
    · intro z _
      change plant.lieG (plant.lieF Prod.fst) z (1,0) ≠ 0
      rw [hf, lieG, fderiv_snd]
      exact one_ne_zero
  · change plant.HasChannelDegreeOn Prod.fst univ (0,1) 1
    refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
    · intro i hi z _
      obtain rfl : i = 0 := by omega
      exact differentiableAt_fst
    · intro i hi
      omega
    · intro z _
      change plant.lieG Prod.fst z (0,1) ≠ 0
      rw [lieG, fderiv_fst]
      exact one_ne_zero

theorem definition_3_5 (a : ℝ) : plant.IsIHOCBF ℝ ℝ ℝ Prod.fst univ dirs 2 a := by
  refine ⟨orders, W, gains, channels, ⟨⟨.inl (), rfl⟩, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl,
    ⟨fun _ n ↦ n, ?_⟩, ?_, certificate a⟩
  · rintro _ ⟨(_ | _), rfl⟩ <;> simp [orders]
  · intro n
    simp [dirs, W]
  · intro z
    simp [dirs, W, Examples.IntegralBounds.bounds]

def path (t : ℝ) : State := ((Real.exp (-t), -2 * Real.exp (-t)), Real.exp (-t))

theorem solution : IsSolutionFrom (W.system.closedLoop feedback) path 0 := by
  intro t _
  have he := (hasDerivAt_id' t).neg.exp
  have hd := (he.prodMk (he.const_mul (-2))).prodMk he
  convert hd.hasDerivWithinAt using 1
  · rfl
  · ext <;> simp [W, IntegralExtension.system, augment, closedLoop, feedback, path, plant,
      Examples.IntegralBounds.integrator, Examples.SingleIntegrator.integrator] <;> ring

theorem start : path 0 ∈ W.jointRegion Prod.fst gains 2 0 := by
  constructor
  · intro i hi
    change 0 ≤ W.system.hocbfPsi out gains i (0, path 0)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · norm_num [out, integralOutput, path]
    · rw [first]
      norm_num [path]
  · rw [AuxiliaryBounds.region_eq_box_of_one (fun _ ↦ rfl)]
    change (path 0).2 ∈ (Examples.IntegralBounds.bounds 0 1).box
    rw [Examples.IntegralBounds.box]
    norm_num [path]

/-- The projected trajectory solves the plant dynamics with the actual
reconstructed control. Its output and the integrated input are both safe. -/
theorem safe :
    IsSolutionFrom (plant.closedLoop (liftedInput W.R W.J feedback path))
      (fun t ↦ (path t).1) 0 ∧
    ∀ t ≥ 0, (path t).1 ∈ safeSet Prod.fst ∧
      liftedInput W.R W.J feedback path (t, (path t).1) ∈ plant.inputs :=
  (certificate 0).project (fun _ _ _ hr ↦ hr.le) (Examples.IntegralBounds.bounds_sign 0 1)
    solution start (fun _ _ ↦ selection _)

example : W.system.IsHOCBFWith out gains 2 0 := (certificate 0).toHOCBFWith

example : IsTimeVaryingInvariantFrom (W.system.closedLoop feedback) (W.region Prod.fst gains 2) 0 :=
  (certificate 0).forwardInvariant (fun _ _ _ hr ↦ hr.le) (fun _ _ _ _ _ ↦ selection _)

end

end IntegralBarrierChecks
