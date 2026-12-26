module

public import Examples.PACBFPolicy
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Initial robust ACC program in §6.2.3 and a scalar holding margin

Only the main row is tightened. The objective, physical box, auxiliary
inequality and both soft penalties are those of the original program.
-/

open Set SafeAutonomyCBF.PACBF
open Examples.PACBFACC

namespace Examples.PACBFHold

@[expose] public noncomputable section

def η : ℝ := Real.exp (-12)
def uStar : ℝ := 64746 / 10
def aStar : ℝ := (uStar - 2001 / 10) / 1650
def rStar : ℝ := 1 + (178 / 100) * η / 90
def nu (m : ℝ) : ℝ := (aStar + 1261 / 1000 - 89 / 100 * rStar + m) / 90

def best (m : ℝ) : Cmd := ((uStar, nu m), rStar, ![0, 160 - 8 * aStar])

def Q := point noisyRoad 0 2 (9 / 20) η PACBFForce.start (1 / 10)

def tightened (m : ℝ) := { Q with offset := fun w ↦ Q.offset w - m }

@[simp] theorem tightened_zero : tightened 0 = Q := by
  simp [tightened]

theorem η_pos : 0 < η := Real.exp_pos _

theorem η_le : η ≤ 1 / 13 := by
  rw [η, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (12 : ℝ)])

theorem rStar_bounds : 1 ≤ rStar ∧ rStar ≤ 101 / 100 := by
  unfold rStar
  constructor <;> linarith [η_pos, η_le]

theorem nu_bounds : 0 ≤ nu 0 ∧ nu 0 ≤ 1 / 20 := by
  norm_num [nu, aStar, uStar]
  constructor <;> linarith [rStar_bounds.1, rStar_bounds.2]

theorem nu_eq (m : ℝ) : nu m = nu 0 + m / 90 := by
  unfold nu
  ring

theorem nu_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ nu m := by
  rw [nu_eq]
  exact add_nonneg nu_bounds.1 (div_nonneg hm (by norm_num))

theorem row_initial (m : ℝ) :
    -aStar - 9 / 20 + nu m * 90 + 1 / 10 * (-(811 / 100)) + rStar * (89 / 100) = m := by
  unfold nu
  ring

end

end Examples.PACBFHold
