module

import Examples.ACCMargin
import Examples.ACCTable
import Mathlib.Tactic.NormNum

/-! # Unit mismatches in the force limits of Table 4.1

Each witness compares a proposed numerical check with membership in the
physical input interval. Only the actuator bounds are tested here.
-/

open Set Examples.ACCResistance

namespace ACCUnitMismatch

/-- The dimensionless bounds reject a legal force if applied to force per mass. -/
theorem mass_scale_false_rejection :
    (1650 : ℝ) ∈ table.system.inputs ∧
    1650 / table.mass = 1 ∧
    1650 / table.mass ∉ Icc (-table.cd) table.ca := by
  rw [table.force_iff]
  norm_num [mem_Icc, table]

/-- Using acceleration limits on a dimensionless reading admits a full g of thrust. -/
theorem gravity_scale_false_acceptance :
    let u := table.mass * table.gravity
    u = 32373 / 2 ∧ u ∉ table.system.inputs ∧
    u / (table.mass * table.gravity) = 1 ∧
    u / (table.mass * table.gravity) ∈ Icc (-table.cd * table.gravity)
      (table.ca * table.gravity) := by
  simp only [table.force_iff]
  norm_num [mem_Icc, table]

/-- At 6 m/s resistance makes net acceleration more negative than the
lower bound on force per mass, even for legal maximum braking. -/
theorem braking_false_rejection :
    table.lower ∈ table.system.inputs ∧
    table.acceleration 6 table.lower = -(65137 / 16500) ∧
    table.acceleration 6 table.lower ∉ Icc (-table.cd * table.gravity)
      (table.ca * table.gravity) := by
  refine ⟨⟨le_rfl, table.ordered⟩, ?_⟩
  norm_num [mem_Icc, Model.acceleration, Model.lower, Model.resistance, Real.sign_of_pos, table]

/-- At the unshifted upper acceleration bound the force already exceeds
the actuator limit by exactly the resistance. -/
theorem propulsion_false_acceptance :
    let u := table.upper + table.resistance 6
    u = 65137 / 10 ∧ u ∉ table.system.inputs ∧
    table.acceleration 6 u = 981 / 250 ∧
    table.acceleration 6 u ∈ Icc (-table.cd * table.gravity) (table.ca * table.gravity) := by
  simp only [table.force_iff]
  norm_num [mem_Icc, Model.acceleration, Model.upper, Model.resistance, Real.sign_of_pos, table]

/-- Coasting decelerates at the table speed. Compensating drag is admissible
and gives exactly zero net acceleration. -/
theorem coasting_and_compensation :
    (0 : ℝ) ∈ table.system.inputs ∧ table.acceleration 6 0 = -(391 / 16500) ∧
    table.resistance 6 = 391 / 10 ∧ table.resistance 6 ∈ table.system.inputs ∧
    table.acceleration 6 (table.resistance 6) = 0 := by
  rw [table.force_iff, table.force_iff]
  norm_num [Model.acceleration, Model.resistance, Real.sign_of_pos, table]

end ACCUnitMismatch
