module

import Examples.RACBFPhysical
import Examples.RACBFProjection
import Examples.RACBFVehicle
import Examples.PACBFTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 128: physical viability does not supply a feasible RACBF decision

The vehicle and the road are unchanged. The initial speed and distance differ
from those in Figure 6.10. The first main level is deliberately negative.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples Examples.ACC
open Examples.ACCResistance (table Model)
open Examples.PACBFACC (noisyRoad)
open Examples.RACBFPhysical

namespace Counterexamples.RACBFACC

noncomputable section

theorem deficit (r q : ℝ) :
    Examples.RACBFACC.margin (1/10) noisyRoad 0 0 0 start r q = -664663 / 2000000 := by
  rw [Examples.RACBFACC.margin, RACBF.Gap.matched]
  norm_num [noisyRoad, ForceBounds.lower, PACBFForce.limits, start, gap, rel, table,
    Model.acceleration, Model.resistance, Real.sign_of_pos]

theorem impossible (η P target κ r q : ℝ) :
    ¬ (Examples.RACBFACC.tuned η P target κ noisyRoad 0 0 0 start r q).IsFeasible := by
  rw [Examples.RACBFACC.tuned, Examples.RACBFACC.feasible_iff, deficit]
  norm_num

theorem counterexample128 :
    (∀ t, force ∈ (noisyRoad.box.atTime t).inputs) ∧
    (∃ y, Sol y ∧ Safe y) ∧
    RACBF.Gap.level (1/10) 0 (gap table.l₀ start) (rel table.vp start) 3 0 = -12/5 ∧
    (start, (3 : ℝ), (0 : ℝ)) ∉ RACBF.safe RACBFVehicle.S RACBFVehicle.A RACBFVehicle.D 0 ∧
    ¬ (Examples.RACBFACC.comparison noisyRoad 0 0 0 start 3 0).IsFeasible := by
  refine ⟨fun t ↦ (noisyRoad.mem_iff t _).mpr physical.1, physical.2, ?_, ?_,
    impossible _ _ _ _ _ _⟩
  · norm_num [RACBF.Gap.level, gap, rel, table, start]
  · rw [RACBFVehicle.safe_iff]
    norm_num [RACBF.Gap.level, gap, rel, table, start]

/-- The incompatibility already concerns the actual Lie rows, without
choosing any cost, tracking slack, or auxiliary actuation bound. -/
theorem no_joint_input (r q : ℝ) :
    ¬ ∃ u ∈ (noisyRoad.box.atTime 0).inputs, ∃ ν,
      (u, ν) ∈ RACBF.inputs RACBFVehicle.S RACBFVehicle.A RACBFVehicle.D 0 (start, r, q) := by
  rintro ⟨u, hu, ν, hz⟩
  have h := (RACBFVehicle.inputs_iff 0 start r q u ν (by norm_num [start])).mp hz
  exact impossible (Real.exp (-4)) (1/2) 3 (1/10) r q
    ⟨_, (Examples.RACBFACC.command_iff _ _ _ _ _ _ _ _ _).mpr
    ⟨hu, h.2, h.1⟩⟩

end

end Counterexamples.RACBFACC
