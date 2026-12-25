module

import Examples.PACBFTube
import Examples.RACBFProjection
import Examples.RACBFVehicle
import Examples.RACBFOptimal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # What the two disturbance radii change at the initial ACC state -/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples Examples.RACBFACC
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model)
open Examples.PACBFForce (start)
open Examples.PACBFACC (noisyRoad)

namespace RACBFACCNoise

noncomputable section

theorem initial :
    (start, (3 : ℝ), (0 : ℝ)) ∈
      RACBF.safe RACBFVehicle.S RACBFVehicle.A RACBFVehicle.D 0 ∧
    RACBF.Gap.level (1/10) 0 90 (-611/100) 3 0 = 259/100 ∧
    RACBF.Gap.level (1/10) 4 90 (-611/100) 3 0 = -141/100 ∧
    RACBF.Gap.level (3/25) 4 90 (-611/100) 3 0 = 33/100 := by
  rw [RACBFVehicle.safe_iff]
  norm_num [start, gap, rel, table, RACBF.Gap.level]

/-- Exact loss budget at this state. No auxiliary state or CLF tuning
can change the left endpoint test under matched gains. -/
theorem budget (ρ σ r q : ℝ) :
    margin (1/10) noisyRoad 0 ρ σ start r q =
      501223/110000 - (σ + 11/10 * ρ) := by
  rw [margin, RACBF.Gap.matched]
  norm_num [noisyRoad, ForceBounds.lower, PACBFForce.limits, start, gap, rel, table,
    Model.acceleration, Model.resistance, Real.sign_of_pos]
  ring

theorem comparison_iff (ρ σ r q : ℝ) :
    (comparison noisyRoad 0 ρ σ start r q).IsFeasible ↔
      σ + 11/10 * ρ ≤ 501223/110000 := by
  rw [comparison, tuned, feasible_iff, budget, sub_nonneg]

theorem contrast (r q : ℝ) :
    (∃ z, (comparison noisyRoad 0 0 0 start r q).IsOptimal z) ∧
    margin (1/10) noisyRoad 0 4 (9/10) start r q = -81777/110000 ∧
    ¬ (comparison noisyRoad 0 4 (9/10) start r q).IsFeasible := by
  rw [budget, comparison_iff]
  refine ⟨(optimum_iff _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)).mpr
    ((comparison_iff 0 0 r q).mpr (by norm_num)), ?_⟩
  norm_num

/-- Exact first main gain threshold for the full rectangle. We keep
the auxiliary gains fixed and distinguish membership from feasibility. -/
theorem gain_iff (k : ℝ) :
    ((gained k (5/1000) (495/1000) 3 (1/10) noisyRoad 0 4 (9/10) start 3 0).IsFeasible ↔
      309189/2819300 ≤ k) ∧
    (0 ≤ RACBF.Gap.level k 4 (gap table.l₀ start) (rel table.vp start) 3 0 ↔
      337/2900 ≤ k) := by
  rw [feasible_iff]
  norm_num [margin, RACBF.Gap.cap, RACBF.Gap.level, noisyRoad, ForceBounds.lower,
    PACBFForce.limits, start, gap, rel, table, Model.acceleration, Model.resistance,
    Real.sign_of_pos]
  constructor <;> constructor <;> intro h <;> linarith

/-- At an intermediate gain there is an optimizer but a first-level
initial condition is missing. -/
example :
    (∃ z, (gained (11/100) (5/1000) (495/1000) 3 (1/10) noisyRoad 0 4 (9/10)
      start 3 0).IsOptimal z) ∧
    ¬ 0 ≤ RACBF.Gap.level (11/100) 4 (gap table.l₀ start) (rel table.vp start) 3 0 := by
  rw [optimum_iff _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num),
    (gain_iff _).1, (gain_iff _).2]
  norm_num

end

end RACBFACCNoise
