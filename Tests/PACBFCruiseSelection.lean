module

import Examples.PACBFCruiseSelection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Changing the horizon of a fixed SACC trajectory in Example 6.2 -/

open Set SafeAutonomyCBF Examples.ACC Examples.ACC.PACBF

namespace PACBFCruiseSelection

noncomputable section

/-- The ego car travels one unit faster. The required distance is one,
and the actual distance decreases from three to one in two seconds. -/
def car (t : ℝ) : ℝ × ℝ := (2, 3 - t)

theorem solution (d : ℝ) :
    IsSolutionOn ((sys 1 (-1) 1).closedLoop (fun _ ↦ 0)) car (Icc 0 d) := by
  intro t _
  rw [dynamics, show rel 1 (car t) = -1 by norm_num [rel, car]]
  exact ((hasDerivAt_const t (2 : ℝ)).prodMk
    ((hasDerivAt_id' t).const_sub 3)).hasDerivWithinAt

/-- Every segment ending strictly before contact admits a single dynamic
auxiliary witness. Even weak initial and execution rows cannot include
the contact instant. Physical acceleration stays zero on both sides. -/
theorem selection_iff {d : ℝ} (hd : 0 ≤ d) :
    (∃ p ν : ℝ → ℝ, 0 ≤ p 0 ∧ 0 ≤ level 1 1 (car 0) (p 0) ∧
      (∀ t ∈ Icc 0 d, HasDerivWithinAt p (ν t) (Icc 0 d) t) ∧
      ∀ t ∈ Icc 0 d, accepts 1 (-1) 1 1 (car t) (p t) (ν t) 1 0) ↔ d < 2 := by
  rw [← strict_gap_iff_selection (δ := 1) hd (solution d)
    (by norm_num [mem_Icc]) (by norm_num [car])]
  change (∀ t ∈ Icc 0 d, (1 : ℝ) < 3 - t) ↔ _
  constructor
  · intro h
    linarith [h d (right_mem_Icc.mpr hd)]
  · intro h t ht
    linarith [ht.2]

end

end PACBFCruiseSelection
