module

import Examples.ACCTable
import Examples.ACCMatrix
import Mathlib.Tactic.NormNum

/-! # Counterexample 67: a spurious feasible decision in the printed (4.36)

Physical data from Table 4.1 and gains from Fig. 4.5. The state is
deliberately chosen, not claimed to occur on the book's simulated path.
-/

open Examples.ACCResistance
open Examples.ACC (gap rel output)

namespace ACCMatrixTest

noncomputable section

def state : ℝ × ℝ := (19, 76 / 5)

theorem levels :
    gap table.l₀ state = 26 / 5 ∧ rel table.vp state + 1 * gap table.l₀ state = 9 / 100 ∧
    table.candidate 1 2 state = 194 / 375 ∧ table.speedLimit 1 2 = 2472 / 125 := by
  norm_num [state, table, gap, rel, Model.candidate, ratio, Model.speedLimit]

theorem data :
    table.resistance state.1 = 3707 / 20 ∧
    table.cap 1 2 state * table.mass = -(158983 / 20) ∧
    table.margin 1 2 state = -(2681 / 3000) ∧
    table.soft desired rate state (-8000) = 329569 / 1100 := by
  norm_num [state, table, Model.margin, Model.cap, Model.resistance, Real.sign_of_pos,
    Model.soft, Model.acceleration, desired, rate, gap, rel]

theorem witness :
    table.matrixRows 1 2 desired rate state .printed (-8000, 300) := by
  rw [Model.matrix_iff, Model.printed_iff, limits.1]
  norm_num [data.2.2.2, data.1, levels.2.2.1]
  norm_num [state, table, Model.cap, Model.resistance, Real.sign_of_pos, gap, rel, ratio]

theorem no_physical :
    ¬ (table.program 1 2 desired rate penalty positive.2.2.1.le state).IsFeasible := by
  rw [table.program_iff 1 2 _ _ _ _ one_pos zero_lt_two (by norm_num [state])
    (by rw [levels.2.2.2]; norm_num [state]), data.2.2.1]
  norm_num

/-- The state even lies in both levels and below the candidate speed cap.
The physical problem has no feasible decision, regardless of slack. -/
theorem counterexample67 :
    0 < state.1 ∧ state ∈ table.system.hocbfRegion (output table.l₀) (gains 1 2) 2 0 ∧
    state.1 < table.speedLimit 1 2 ∧ 0 < table.candidate 1 2 state ∧
    table.matrixRows 1 2 desired rate state .printed (-8000, 300) ∧
    (-8000 : ℝ) < table.lower ∧
    ¬ ∃ z, table.matrixRows 1 2 desired rate state .physical z := by
  refine ⟨by norm_num [state], ?_, ?_, ?_, witness, ?_, ?_⟩
  · rw [table.region_iff, levels.2.1, levels.1]
    norm_num
  · rw [levels.2.2.2]
    norm_num [state]
  · rw [levels.2.2.1]
    norm_num
  · rw [limits.1]
    norm_num
  · rintro ⟨z, hz⟩
    exact no_physical ⟨z, (table.physical_feasible 1 2 desired rate penalty
      positive.2.2.1.le state z).mp hz⟩

end
end ACCMatrixTest
