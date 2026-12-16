module

import Examples.IntegralBarrier
import ILeanSafeAutonomyCBF.Synthesis.HOCBFQP
import Mathlib.Tactic.NormNum

/-! # Counterexample 46. Omitting the auxiliary rows

At the origin the main row n + ν ≥ 0 accepts (0,2). The actuator is
already in its box. Its upper margin requires ν ≤ 1. Even arbitrarily
large CLF slack cannot make the same pair admissible in the integral QP.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.IntegralBarrier

namespace HOCBFQPCounterexample

noncomputable section

def p : Point := (0, (0, 0), 0)
def u : Plane := (0, 2)

theorem omitting_auxiliary_rows (soft : AffineConstraint Plane) (effort : Plane → ℝ) :
    p.2.2 ∈ W.bounds.box ∧
    (W.system.hocbfQP out gains 2 p Empty.elim soft effort 1 zero_le_one).Feasible
      (u, soft.linear u - soft.bound) ∧
    ∀ δ, ¬ (W.ihocbfQP Prod.fst gains 2 p Empty.elim soft effort 1 zero_le_one).Feasible
      (u, δ) := by
  refine ⟨?_, hocbfQP_feasible_iff.mpr ⟨⟨⟨mem_univ _, mem_univ _⟩, ?_⟩, fun i ↦ i.elim, le_rfl⟩,
    ?_⟩
  · change (0 : ℝ) ∈ (Examples.IntegralBounds.bounds 0 1).box
    rw [Examples.IntegralBounds.box]
    exact ⟨le_rfl, zero_le_one⟩
  · change 0 ≤ W.system.hocbfValue out gains 2 p u
    rw [value]
    norm_num [p, u]
  · intro δ h
    have hu := (IntegralExtension.ihocbfQP_feasible_iff.mp h).1.1.2
    change (2 : ℝ) ∈ (Examples.IntegralBounds.bounds 0 1).inputs
      Examples.IntegralBounds.integrator (0, 0) at hu
    rw [Examples.IntegralBounds.inputs] at hu
    norm_num at hu

end
end HOCBFQPCounterexample
