module

import Examples.ACCUnits
import Examples.ACCMatrix
import Examples.ACCTable
import all Tests.ACCQP
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Table 4.1 and the scales in Figs. 4.5, 4.6 and 4.8

The bounds and the first optimum are exact statements about the ACC model.
Decoding an ordinate is conditional on the choice of a plotting convention.
-/

open Set Examples.ACCResistance ACCPointTests

namespace ACCUnitsTests

/-- The corrected actuator block in (4.36) imposes the same bounds at any slack. -/
theorem physical_scales (A : Model) (d : ℝ × ℝ) :
    (A.limitsBlock .physical d ↔
      A.forcePerMass d.1 ∈ Icc (-A.cd * A.gravity) (A.ca * A.gravity)) ∧
    (A.limitsBlock .physical d ↔ A.forceRatio d.1 ∈ Icc (-A.cd) A.ca) :=
  ⟨(A.physical_iff d).trans (A.input_iff_forcePerMass d.1),
    (A.physical_iff d).trans (A.input_iff_forceRatio d.1)⟩

/-- The physical interval and both of its images are exact, with no rounding. -/
theorem input_ranges :
    table.system.inputs = Icc (-(32373 / 5)) (32373 / 5) ∧
    table.forcePerMass '' table.system.inputs = Icc (-(981 / 250)) (981 / 250) ∧
    table.forceRatio '' table.system.inputs = Icc (-(2 / 5)) (2 / 5) := by
  refine ⟨?_, ?_, ?_⟩
  · change Icc table.lower table.upper = _
    rw [limits.1, limits.2]
  · rw [table.forcePerMass_image]
    norm_num [table]
  · rw [table.forceRatio_image]
    rfl

/-- At 6 m/s, resistance shifts both endpoints by 391/16500 m/s². -/
theorem net_range :
    table.resistance initial.1 = 391 / 10 ∧
    table.acceleration initial.1 '' table.system.inputs =
      Icc (-(65137 / 16500)) (12871 / 3300) := by
  rw [table.acceleration_image]
  norm_num [initial, table, Model.resistance, Real.sign_of_pos]

theorem net_bounds (u : ℝ) :
    u ∈ table.system.inputs ↔
      table.acceleration initial.1 u ∈ Icc (-(65137 / 16500)) (12871 / 3300) := by
  rw [table.input_iff_acceleration, net_range.1]
  norm_num [table]

/-- These identities use the *same* force, including at both saturation limits. -/
theorem same_force (u : ℝ) :
    table.forcePerMass u * 1650 = u ∧ table.forceRatio u * (32373 / 2) = u ∧
    table.forceRatio u = table.forcePerMass u / (981 / 100) ∧
    table.acceleration initial.1 u = table.forcePerMass u - 391 / 16500 ∧
    table.acceleration initial.1 u < table.forcePerMass u := by
  obtain ⟨hm, hg⟩ := table.recover_force u
  refine ⟨hm, ?_, table.forceRatio_eq u, ?_,
    table.acceleration_lt_forcePerMass (by norm_num [initial]) u⟩
  · rw [show table.mass * table.gravity = 32373 / 2 by norm_num [table]] at hg
    exact hg
  · rw [table.acceleration_eq_forcePerMass, net_range.1]
    norm_num [table]

/-- The physical QP with the candidate row, including the gains in Fig. 4.8. -/
theorem first_readings {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 1 ≤ p + q)
    {d : ℝ × ℝ} (hd : (qp p q initial).IsOptimal d) :
    d.1 = 32373 / 5 ∧ table.forcePerMass d.1 = 981 / 250 ∧
    table.forceRatio d.1 = 2 / 5 ∧ table.acceleration initial.1 d.1 = 12871 / 3300 := by
  rw [(first_unique hp hq hs d).mp hd]
  rw [(same_force firstDecision.1).2.2.2.1]
  norm_num [firstDecision, Model.forcePerMass, Model.forceRatio, table]

/-- A hypothetical exact reading of 0.4 has three different inverse images. -/
theorem decode (u : ℝ) :
    (table.forcePerMass u = 2 / 5 ↔ u = 660) ∧
    (table.forceRatio u = 2 / 5 ↔ u = 32373 / 5) ∧
    (table.acceleration initial.1 u = 2 / 5 ↔ u = 6991 / 10) := by
  obtain ⟨hm, hg, _, ha, _⟩ := same_force u
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith only [h, hm, hg, ha]

/-- A coarse band around the upper dashed line separates the three
predictions. No exact measurement from a raster image is assumed. -/
theorem figure48_band (d : ℝ × ℝ) (hd : (qp (1 / 2) 1 initial).IsOptimal d) :
    let band := Icc (39 / 100 : ℝ) (41 / 100)
    table.forceRatio d.1 ∈ band ∧ table.forcePerMass d.1 ∉ band ∧
      table.acceleration initial.1 d.1 ∉ band := by
  obtain ⟨_, hm, hg, ha⟩ := first_readings (by norm_num) one_pos (by norm_num) hd
  norm_num [mem_Icc, hm, hg, ha]

end ACCUnitsTests
