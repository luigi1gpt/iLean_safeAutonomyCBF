module

import Examples.RACBFProjection
import Examples.RACBFVehicle
import Examples.PACBFTube
import ILeanSafeAutonomyCBF.Adaptive.RelaxationThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 143. Strictly positive lower levels do not ensure frozen feasibility

The speed is at the upper endpoint of the prescribed band. The same road,
physical state and auxiliary state are used for both disturbance budgets.
The full budget leaves no joint input. With the half budget even zero
force and zero auxiliary acceleration admit a complete decision.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model)
open Examples.PACBFACC (noisyRoad)
open Examples.RACBFACC (margin tuned comparison hard command)

namespace Counterexamples.RACBFThreshold

noncomputable section

def x : ℝ × ℝ := (30, 213)

theorem levels :
    gap table.l₀ x - 3 = 200 ∧
    RACBF.Gap.level (1/10) 4 (gap table.l₀ x) (rel table.vp x) 3 (-3/20) = 1/25 ∧
    (3 : ℝ) - 1 = 2 ∧ (-3 : ℝ)/20 + 1/10 * (3 - 1) = 1/20 := by
  norm_num [RACBF.Gap.level, gap, rel, table, x]

theorem strict :
    x.1 ∈ Ioc (0 : ℝ) 30 ∧
    RACBF.Gap.StrictQualified (1/10) 1 4 (gap table.l₀ x) (rel table.vp x) 3 (-3/20) := by
  unfold RACBF.Gap.StrictQualified
  rw [levels.2.1]
  norm_num [x, gap, table]

theorem nominal_safe :
    (x, (3 : ℝ), (-3 : ℝ)/20) ∈ RACBF.safe Examples.RACBFVehicle.S
      Examples.RACBFVehicle.A Examples.RACBFVehicle.D 0 := by
  rw [Examples.RACBFVehicle.safe_iff]
  norm_num [x, gap, rel, table, RACBF.Gap.level]

theorem cap :
    RACBF.Gap.cap (1/10) 1 (1/10) 1 1 4 (9/10)
      (gap table.l₀ x) (rel table.vp x) 3 (-3/20) = -2821/1000 := by
  rw [RACBF.Gap.matched]
  norm_num [x, gap, rel, table]

theorem minimum :
    table.acceleration x.1 (noisyRoad.lower 0) = -74509/30000 := by
  norm_num [noisyRoad, ForceBounds.lower, Examples.PACBFForce.limits, x, table,
    Model.acceleration, Model.resistance, Real.sign_of_pos]

theorem deficit :
    margin (1/10) noisyRoad 0 4 (9/10) x 3 (-3/20) = -10121/30000 := by
  rw [margin, cap, minimum]
  norm_num

theorem impossible (η P target κ : ℝ) :
    ¬ (tuned η P target κ noisyRoad 0 4 (9/10) x 3 (-3/20)).IsFeasible := by
  rw [tuned, Examples.RACBFACC.feasible_iff, deficit]
  norm_num

/-- Even at maximum braking the main row requires ν ≤ −11171/30000
while the auxiliary row requires ν ≥ −7/200. -/
theorem no_joint_input : hard noisyRoad 0 4 (9/10) x 3 (-3/20) = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨u, ν⟩ ⟨hu, ha, hm⟩
  have hmin : -(74509 : ℝ) / 30000 ≤ table.acceleration x.1 u := by
    rw [← minimum]
    exact div_le_div_of_nonneg_right
      (sub_le_sub ((noisyRoad.mem_iff 0 u).mp hu).1 le_rfl) table.mass_pos.le
  have hlo : -7 / 200 ≤ ν := by
    unfold RACBF.Gap.aux at ha
    linarith
  have hhi : ν ≤ -11171 / 30000 := by
    rw [show gap table.l₀ x = 203 by norm_num [gap, table, x],
      show rel table.vp x = -1611/100 by norm_num [rel, table, x]] at hm
    dsimp only [RACBF.Gap.main] at hm
    linarith
  linarith

theorem half_budget :
    (comparison noisyRoad 0 2 (9/20) x 3 (-3/20)).Feasible (command x 3 (-3/20) 0 0) := by
  apply (Examples.RACBFACC.gained_command_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨noisyRoad.zero_mem 0, ?_, ?_⟩
  · norm_num [RACBF.Gap.aux]
  · norm_num [RACBF.Gap.main, x, gap, rel, table, Model.acceleration, Model.resistance,
      Real.sign_of_pos]

theorem counterexample143 :
    x.1 ∈ Ioc (0 : ℝ) 30 ∧
    RACBF.Gap.StrictQualified (1/10) 1 4 (gap table.l₀ x) (rel table.vp x) 3 (-3/20) ∧
    margin (1/10) noisyRoad 0 4 (9/10) x 3 (-3/20) = -10121/30000 ∧
    hard noisyRoad 0 4 (9/10) x 3 (-3/20) = ∅ ∧
    (∀ η P target κ, ¬ (tuned η P target κ noisyRoad 0 4 (9/10) x 3 (-3/20)).IsFeasible) ∧
    (comparison noisyRoad 0 2 (9/20) x 3 (-3/20)).Feasible (command x 3 (-3/20) 0 0) :=
  ⟨strict.1, strict.2, deficit, no_joint_input, impossible, half_budget⟩

end

end Counterexamples.RACBFThreshold
