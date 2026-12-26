module

public import Examples.PACBFHoldData
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! # The evolving first penalty on a physical hold in §6.2.3

Local time starts at the initial ACC sample. A fixed auxiliary input
induces a ramp, even though the physical force and last weight are held.
-/

open Set SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model)
open Examples.PACBFForce (start)

namespace Examples.PACBFHold

@[expose] public noncomputable section

def penalty (m t : ℝ) := 1 / 10 + nu m * t

def level (m : ℝ) (f : ℝ → ℝ × ℝ) (t : ℝ) :=
  RobustGap.level 2 (gap table.l₀ (f t)) (rel table.vp (f t)) (penalty m t)

def margin (m : ℝ) (f : ℝ → ℝ × ℝ) (t : ℝ) :=
  RobustGap.row 2 (9 / 20) (gap table.l₀ (f t)) (rel table.vp (f t))
    (penalty m t) (table.acceleration (f t).1 uStar) (nu m) rStar

theorem penalty_deriv (m t : ℝ) : HasDerivAt (penalty m) (nu m) t := by
  have hh := ((hasDerivAt_id' t).const_mul (nu m)).const_add (1 / 10)
  rw [mul_one] at hh
  exact hh

theorem level_start (m : ℝ) {f : ℝ → ℝ × ℝ} (h : f 0 = start) :
    level m f 0 = 89 / 100 := by
  norm_num [level, h, penalty, RobustGap.level, gap, rel, start, table]

theorem margin_start (m : ℝ) {f : ℝ → ℝ × ℝ} (h : f 0 = start) :
    margin m f 0 = m := by
  have h₀ := level_start m h
  unfold level at h₀
  rw [margin, RobustGap.row, h₀, h]
  convert row_initial m using 1
  norm_num [start, gap, rel, penalty, Model.acceleration, Model.resistance,
    Real.sign_of_pos, table, aStar]

end

end Examples.PACBFHold
