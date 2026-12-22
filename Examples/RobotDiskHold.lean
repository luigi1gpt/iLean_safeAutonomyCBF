module

public import Examples.RobotDisks
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Section 5.2.6. Exact motion on a straight constant-acceleration hold

The argument t is absolute time. The clock determines the elapsed time
and the exact position and speed increments at the next decision.
-/

open Set SafeAutonomyCBF

namespace Examples.RobotDisks

@[expose] public noncomputable section

def axisHold (n : ℕ) (x v a : ℝ) (t : ℝ) : State :=
  axis (x + v * (t - O.τ.tick n) + a * (t - O.τ.tick n) ^ 2 / 2)
    (v + a * (t - O.τ.tick n))

theorem axisHold_start (n : ℕ) (x v a : ℝ) :
    axisHold n x v a (O.τ.tick n) = axis x v := by
  simp [axisHold]

theorem axisHold_end (n : ℕ) (x v a : ℝ) :
    axisHold n x v a (O.τ.tick (n + 1)) = axis (x + v / 10 + a / 200) (v + a / 10) := by
  simp only [axisHold, tick, Nat.cast_add, Nat.cast_one]
  congr 1 <;> ring

theorem axisHold_ode (n : ℕ) (x v a : ℝ) :
    IsSolutionOn (S.closedLoop fun _ ↦ !₂[0, a]) (axisHold n x v a)
      (Icc (O.τ.tick n) (O.τ.tick (n + 1))) := by
  intro t _
  have h := (hasDerivAt_id' t).sub_const (O.τ.tick n)
  have hp : HasDerivAt (fun s ↦ x + v * (s - O.τ.tick n) + a * (s - O.τ.tick n) ^ 2 / 2)
      (v + a * (t - O.τ.tick n)) t := by
    convert! ((h.const_mul v).const_add x).add (((h.fun_pow 2).const_mul a).div_const 2) using 1
    norm_num
    ring
  have hv : HasDerivAt (fun s ↦ v + a * (s - O.τ.tick n)) a t := by
    simpa only [mul_one] using (h.const_mul a).const_add v
  rw [ControlAffineSystem.closedLoop, dynamics]
  simp only [flow, axisHold, axis, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  exact (hp.prodMk ((hasDerivAt_const t (28 : ℝ)).prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk hv))).hasDerivWithinAt

end
end Examples.RobotDisks
