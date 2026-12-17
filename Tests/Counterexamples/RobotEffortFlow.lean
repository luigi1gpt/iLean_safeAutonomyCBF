module

import Examples.RobotCost
import Examples.RobotHold
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # Counterexample 55. Exact hold from the stage-cost trial of counterexample 45

The initial force is one newton. Holding the augmented input (0, ν)
fixes the force rate, so the physical force is affine in time.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.Unicycle Examples.Robot

namespace RobotEffort

noncomputable section

def path (ν t : ℝ) : Aug :=
  ((-35 + (t ^ 2 / 2 + ν * t ^ 3 / 6) / mass, 0, (t + ν * t ^ 2 / 2) / mass, 0, 0),
    1 + t * ν)

theorem path_start (ν : ℝ) : path ν 0 = (initial, 1) := by
  simp [path, initial]

private theorem path_deriv (ν t : ℝ) :
    HasDerivAt (fun x ↦ (path ν x).1)
      ((t + ν * t ^ 2 / 2) / mass, 0, (1 + t * ν) / mass, 0, 0) t := by
  have d := hasDerivAt_id' t
  have z := hasDerivAt_const t (0 : ℝ)
  have dx : HasDerivAt (fun x ↦ -35 + (x ^ 2 / 2 + ν * x ^ 3 / 6) / mass)
      ((t + ν * t ^ 2 / 2) / mass) t := by
    have dq := ((d.fun_pow 2).div_const 2).add (((d.fun_pow 3).const_mul ν).div_const 6)
    convert! (dq.div_const mass).const_add (-35) using 1
    ring
  have dv : HasDerivAt (fun x ↦ (x + ν * x ^ 2 / 2) / mass) ((1 + t * ν) / mass) t := by
    convert! (d.add (((d.fun_pow 2).const_mul ν).div_const 2)).div_const mass using 1
    ring
  exact dx.prodMk (z.prodMk (dv.prodMk (z.prodMk z)))

theorem path_solution (ν : ℝ) :
    IsSolutionOn ((augmented mass).closedLoop (fun _ ↦ (0, ν))) (path ν) (Icc 0 step) := by
  intro t _
  have ds : HasDerivAt (fun x ↦ 1 + x * ν) ν t := by
    simpa using ((hasDerivAt_id' t).mul_const ν).const_add 1
  rw [closedLoop, augmented_dynamics]
  simp only [flow, V, angle, yaw, path, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  exact ((path_deriv ν t).prodMk ds).hasDerivWithinAt

theorem projected_solution (ν : ℝ) :
    IsSolutionOn ((sys mass).closedLoop (fun p ↦ physical 1 (0, ν) p.1))
      (fun t ↦ (path ν t).1) (Icc 0 step) := by
  intro t _
  rw [closedLoop, dynamics]
  simp only [flow, V, angle, yaw, path, physical, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  exact (path_deriv ν t).hasDerivWithinAt

theorem path_effort (ν : ℝ) :
    holdEffort step 1 (0, ν) = ∫ t in (0 : ℝ)..step, (0 : ℝ) ^ 2 + (path ν t).2 ^ 2 :=
  holdEffort_eq_integral step 1 (0, ν)

end

end RobotEffort
