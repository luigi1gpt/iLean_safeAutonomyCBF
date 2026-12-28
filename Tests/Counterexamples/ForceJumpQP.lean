module

import Examples.UnknownACC
import ILeanSafeAutonomyCBF.EventDriven.GapHold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two frozen ACC programs of counterexample 156

The speed, lead, two resistances, force box and all five monitoring
radii stay fixed. Only the nominal gap changes the feasible interval.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven
open SafeAutonomyCBF.EventDriven.Gap Examples.UnknownACC

namespace Counterexamples.ForceJump

noncomputable section

def car : Examples.ACCResistance.Model where
  mass := 1
  vp := 2
  l₀ := 1
  gravity := 10
  cd := 1
  ca := 1
  f₀ := 1
  f₁ := 1
  f₂ := 1
  mass_pos := by norm_num
  lead_nonneg := by norm_num
  distance_pos := by norm_num
  gravity_pos := by norm_num
  cd_pos := by norm_num
  ca_pos := by norm_num
  coulomb_pos := by norm_num
  viscous_pos := by norm_num
  drag_pos := by norm_num

def estimate := nominal car (1/2) 1 (3/2) (by norm_num) (by norm_num) (by norm_num)
def A : Gap.Model := ⟨car.mass, car.mass_pos, estimate.resistance, car.vp, 0, 0⟩
def B (b : ℝ) : Box := ⟨1, b, 1/20, 2, 1/20, 1/20, 1/20, by norm_num⟩

theorem vertex (b : ℝ) : Minimum A (B b) (19/20) := by
  have h := quadratic_minimum (A := A) (B := B b) (c₀ := 1/2) (c₁ := 1) (c₂ := 3/2)
    (by norm_num) (fun v hv ↦ by
      have hl : 1 - 1 / 20 ≤ v := hv.1
      change estimate.resistance v = _
      rw [← estimate.moving_eq (by linarith)]
      rfl)
  convert h using 1
  norm_num [A, B, car, max_def, min_def]

def Q (b : ℝ) : Decision :=
  ⟨A, B b, 19/20, vertex b, -10, 10, by norm_num, 3, 2, 5, by norm_num, 1, by norm_num⟩

def b₀ : ℝ := 237 / 800

theorem corner (b u : ℝ) :
    A.row ((B b).corner (19 / 20)) u = b - b₀ + (3 - u) := by
  norm_num [A, B, Gap.Model.row, Gap.Model.second, Gap.Model.rate, Reading.gap,
    Box.corner, estimate, nominal, car, Examples.ACCResistance.Model.resistance,
    Real.sign_of_pos, b₀]
  ring

theorem cap (b : ℝ) : (Q b).cap = b - b₀ + 3 := by
  change A.row ((B b).corner (19 / 20)) 0 * 1 = _
  rw [corner, sub_zero, mul_one]

theorem hard₀ : (Q b₀).qp.hard = Icc (-10) 3 := by
  change Icc (-10 : ℝ) (min 10 (Q b₀).cap) = _
  norm_num [cap]

theorem hard₂ : (Q (b₀ + 2)).qp.hard = Icc (-10) 5 := by
  change Icc (-10 : ℝ) (min 10 (Q (b₀ + 2)).cap) = _
  norm_num [cap, b₀]

theorem budget (b : ℝ) : (Q b).Reserve b 1 0 := by
  constructor <;> norm_num [Q, A, B, estimate, nominal, car,
    Examples.ACCResistance.Model.resistance, Real.sign_of_pos]

theorem residual (b u : ℝ) : (Q b).qp.residual u = 11 - 2 * u := by
  norm_num [Q, Decision.qp, B, A, Gap.Model.speedDrift, estimate, nominal, car,
    Examples.ACCResistance.Model.resistance, Real.sign_of_pos]
  ring

theorem cost (b : ℝ) (z : ℝ × ℝ) : (Q b).qp.cost z = (z.1 - 3) ^ 2 + z.2 ^ 2 := by
  norm_num [Q, PointProblem.cost, Decision.qp, A, car]

end

end Counterexamples.ForceJump
