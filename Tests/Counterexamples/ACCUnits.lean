module

import all Tests.ACCResistance
import Mathlib.Tactic.NormNum

/-! # Counterexample 60: acceleration and force after (4.6)

An acceleration cap below the numerical value of the *force* lower bound
need not cause a conflict. Conversely, a cap above that value need not rule
out a conflict. Both states meet the order-two initial conditions.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)
open Examples.ACCResistance ACCResistanceTests

namespace Counterexamples.ACCUnits

noncomputable section

def light := car (1/2) (by norm_num)

/-- The printed comparison signals a conflict, yet full braking works in both rows. -/
theorem counterexample60 (t : ℝ) :
    (1, 9/5) ∈ light.system.hocbfRegion (output light.l₀) (gains (5/4) 1) 2 t ∧
    light.cap (5/4) 1 (1, 9/5) = -3/4 ∧ light.lower = -1/2 ∧
    light.cap (5/4) 1 (1, 9/5) < light.lower ∧
    light.lower ∈ light.system.hocbfInputs (output light.l₀) (gains (5/4) 1) 2 (t, 1, 9/5) ∧
    0 ≤ light.system.bookValue (output light.l₀) (gains (5/4) 1) 2 (t, 1, 9/5) light.lower := by
  rw [light.region_iff, light.inputs _ _ _ (by norm_num),
    (light.values _ _ _ (x := (1, 9/5)) (by norm_num) light.lower).2]
  norm_num [Model.cap, Model.lower, Model.upper, Model.resistance, light, car, rel, gap]

/-- Opposite error for mass two. The force comparison misses a true conflict. -/
theorem missed_conflict (t : ℝ) :
    (1, 3/2) ∈ A.system.hocbfRegion (output A.l₀) (gains 2 1) 2 t ∧
    A.cap 2 1 (1, 3/2) = -3/2 ∧ A.lower = -2 ∧
    A.lower < A.cap 2 1 (1, 3/2) ∧
    ¬ (A.system.hocbfInputs (output A.l₀) (gains 2 1) 2 (t, 1, 3/2)).Nonempty := by
  rw [A.region_iff, A.feasible_iff _ _ _ (by norm_num)]
  norm_num [Model.cap, Model.lower, Model.resistance, A, car, rel, gap]

end

end Counterexamples.ACCUnits
