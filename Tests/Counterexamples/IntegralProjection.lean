module

import Examples.IntegralBarrier
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 43. A safe plant state with no compatible lift

q = 0, p = −2 violates the first higher level q+p+z ≥ 0 for every z
in the box [0,1]. Even with a globally feasible smooth augmented feedback,
the plant control reconstructed at z = 0 does not preserve the whole C₁.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.IntegralBarrier

namespace IntegralProjectionCounterexample

noncomputable section

def x (t : ℝ) : Plane :=
  (-2 * t * Real.exp (-t), (2 * t - 2) * Real.exp (-t))

def path (t : ℝ) : State := (x t, 0)

def control (p : ℝ × Plane) : Plane := (-2 * p.2.2 - p.2.1, 0)

theorem recovered : liftedInput W.R W.J feedback path = control := by
  funext p
  simp [liftedInput, W, feedback, path, control]

theorem solution : IsSolutionFrom (W.system.closedLoop feedback) path 0 := by
  intro t _
  have he := (hasDerivAt_id' t).neg.exp
  have hq := ((hasDerivAt_id' t).const_mul (-2)).mul he
  have hp := (((hasDerivAt_id' t).const_mul 2).sub_const 2).mul he
  convert ((hq.prodMk hp).prodMk (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt using 1
  · rfl
  · ext <;> simp [W, IntegralExtension.system, augment, closedLoop, feedback, path, plant,
      Examples.IntegralBounds.integrator, Examples.SingleIntegrator.integrator, x] <;> ring

theorem no_lift (z : ℝ) : (x 0, z) ∉ W.jointRegion Prod.fst gains 2 0 := by
  intro h
  have hi := h.1 1 (by decide)
  change 0 ≤ W.system.hocbfPsi out gains 1 (0, x 0, z) at hi
  rw [first] at hi
  have hz := AuxiliaryBounds.region_subset_box (fun _ ↦ Nat.one_pos) h.2
  change z ∈ (Examples.IntegralBounds.bounds 0 1).box at hz
  rw [Examples.IntegralBounds.box] at hz
  norm_num [x] at hi
  linarith [hz.2]

/-- With z = 0 the actual plant control is allowed everywhere. The main
terminal inequality holds, but the initial higher constraint was lost. -/
theorem projection_without_lift :
    W.IsIHOCBFWith Prod.fst gains 2 0 ∧
    IsTimeVaryingInvariantFrom (W.system.closedLoop feedback) (W.jointRegion Prod.fst gains 2) 0 ∧
    (∀ w, feedback w ∈ W.inputs Prod.fst gains 2 w) ∧
    (∀ p, control p ∈ plant.inputs) ∧
    x 0 ∈ safeSet Prod.fst ∧ (∀ z, (x 0, z) ∉ W.jointRegion Prod.fst gains 2 0) ∧
    ¬ IsForwardInvariantFrom (plant.closedLoop control) (safeSet Prod.fst) 0 := by
  have ha : x 0 ∈ safeSet Prod.fst := by simp [safeSet, x]
  refine ⟨certificate 0, invariant 0, selection,
    fun _ ↦ ⟨mem_univ _, le_rfl, zero_le_one⟩, ha, no_lift, ?_⟩
  have hx : IsSolutionFrom (plant.closedLoop control) x 0 := by
    rw [← recovered]
    exact solutionOn_augment_fst (A := W.aux) (hUn := W.closed) solution
  intro hinv
  have ht := hinv x hx ha 1 zero_le_one
  change 0 ≤ -2 * (1 : ℝ) * Real.exp (-1) at ht
  linarith [Real.exp_pos (-1)]

end
end IntegralProjectionCounterexample
