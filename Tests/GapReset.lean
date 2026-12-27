module

import ILeanSafeAutonomyCBF.EventDriven.GapReset
import Examples.ACCTable
import Mathlib.Tactic.NormNum

/-! # Event-local tests for (7.37)

Use the physical data of Table 4.1 on the moving branch. The nominal
resistance has a larger constant term. Samples below test the update rule,
without claiming that a given optimizer generates these switches.
-/

open Set SafeAutonomyCBF.EventDriven SafeAutonomyCBF.EventDriven.GapReset
open Examples.ACCResistance

namespace GapResetTests

noncomputable section

def car : Data where
  mass := table.mass
  mass_pos := table.mass_pos
  vp := table.vp
  v := 6
  σ₁ := 0
  σ₂ := 1
  σ₃ := 9 / 10
  dσ₂ := 0
  realForce := table.movingResistance
  nominalForce y := table.movingResistance y + 33 / 20

/-- The sample at index zero is padding. Both measured channels at the
first event are used to construct the corrected pair of offsets. -/
def d (n : ℕ) : ℝ × ℝ := if n = 1 then (1, -(1/1000)) else 0

def corrected : ℝ × ℝ := update 0 (driftSum d 1)

theorem first :
    d 1 = car.sample car.v 0 0 ∧ corrected = (1/1000, 1) ∧
    d 2 = car.sample car.v corrected 0 := by
  norm_num [d, car, corrected, driftSum, Finset.sum_range_succ, update, Data.sample,
    Model.movingResistance, table, Prod.ext_iff]

/-- The second innovation is zero. Reusing the entire past creates errors
in both channels with signs reversed relative to the first sample. -/
theorem repeated :
    car.sample car.v (update corrected (driftSum d 2)) 0 = (-1, 1/1000) := by
  rw [car.cumulative first.2.2]
  norm_num [d, Finset.sum_range_succ, Data.mismatch, Prod.ext_iff]

theorem repeat_outside :
    ¬ Inside (car.sample car.v (update corrected (driftSum d 2)) 0) 1 (1/1000) := by
  rw [car.cumulative_inside_iff first.2.2]
  norm_num [d, Finset.sum_range_succ]

/-- Using the previous model speed for the innovation changes the nominal
resistance as well as the first derivative, even with no force switch. -/
theorem stale_speed :
    car.sample car.v (update corrected (car.sample 5 corrected 0)) 0 = (1, -(31/6600)) := by
  rw [car.increment]
  norm_num [car, Data.mismatch, Model.movingResistance, table]

/-- A single innovation at synchronized speed corrects both channels if
the input is retained, even though the actual gain differs from nominal. -/
theorem retained :
    car.sample car.v (update corrected (d 2)) 0 = 0 := by
  rw [car.residual corrected _ car.v 0 0, first.2.2]
  simp [Data.mismatch, Prod.ext_iff]

/-- The new input is admissible. The second derivative hits the exact
threshold, which is insufficient for a strict restart. -/
theorem force_switch :
    (0 : ℝ) ∈ Icc table.lower table.upper ∧ (1650 : ℝ) ∈ Icc table.lower table.upper ∧
    car.sample car.v (update corrected (car.sample car.v corrected 0)) 1650 = (0, 1/10) ∧
    ¬ Inside (car.sample car.v (update corrected (car.sample car.v corrected 0)) 1650) 1
      (1/10) := by
  rw [car.synced_inside_iff, car.increment, limits.1, limits.2]
  norm_num [car, table, Data.mismatch]

/-- The exact threshold for all possible new forces when the previous
command is zero is 0.3924 m/s², with a strict inequality. -/
theorem all_forces (ν : ℝ) :
    (∀ w ∈ Icc table.lower table.upper,
      Inside (car.sample car.v (update corrected (car.sample car.v corrected 0)) w) 1 ν) ↔
    981 / 2500 < ν := by
  have h : (0 : ℝ) ∈ Icc table.lower table.upper := by rw [limits.1, limits.2]; norm_num
  rw [car.synced_all_iff h, limits.1, limits.2]
  norm_num [car, table, max_def]
  rw [mul_comm, ← div_lt_iff₀ (by norm_num : (0 : ℝ) < 1650)]
  norm_num

/-- Exact gain information would make the additional cancellation possible. -/
theorem compensated :
    car.sample car.v (update corrected (0, 1/10)) 1650 = 0 := by
  rw [car.zero_iff corrected _ car.v 0 1650, ← first.2.2]
  norm_num [car, d, table, Data.mismatch, Prod.ext_iff]

end

end GapResetTests
