module

import ILeanSafeAutonomyCBF.Dynamics.TotalDerivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Both partial derivatives contribute to a time-dependent output -/

open Set SafeAutonomyCBF

namespace TotalDerivativeTests

noncomputable section

def output (p : ℝ × ℝ) := p.1 * p.2

theorem smooth (p : ℝ × ℝ) : DifferentiableAt ℝ output p :=
  differentiableAt_fst.mul differentiableAt_snd

/-- In the unit field, the explicit time term is x and the state term is t. -/
theorem rate (t x : ℝ) : totalDerivative (fun _ ↦ 1) output (t, x) = x + t := by
  rw [totalDerivative_eq _ (smooth _)]
  change deriv (fun s ↦ s * x) t + deriv (fun z ↦ t * z) x = x + t
  rw [((hasDerivAt_id' t).mul_const x).deriv, ((hasDerivAt_id' x).const_mul t).deriv,
    one_mul, mul_one]

/-- On [0,1], the solution x(t) = t + 1 gives a rate of (t + 1) + t,
including at both endpoints. -/
theorem along_segment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ s * (s + 1)) ((t + 1) + t) (Icc 0 1) t := by
  have hx : IsSolutionOn (fun _ ↦ 1) (fun s ↦ s + 1) (Icc 0 1) :=
    fun s _ ↦ ((hasDerivAt_id' s).add_const 1).hasDerivWithinAt
  rw [← rate t (t + 1)]
  exact hx.hasDerivWithinAt_totalDerivative ht (smooth _)

example : HasDerivWithinAt (fun s : ℝ ↦ s * (s + 1)) 1 (Icc 0 1) 0 := by
  simpa using along_segment (left_mem_Icc.mpr zero_le_one)

example : HasDerivWithinAt (fun s : ℝ ↦ s * (s + 1)) ((1 + 1) + 1) (Icc 0 1) 1 :=
  along_segment (right_mem_Icc.mpr zero_le_one)

/-- For a scalar state, the identity output recovers the actual closed-loop equation. -/
theorem identity_output {S : ControlAffineSystem ℝ ℝ} {k : ℝ × ℝ → ℝ} {x : ℝ → ℝ}
    {T : Set ℝ} {t : ℝ} (hx : IsSolutionOn (S.closedLoop k) x T) (ht : t ∈ T) :
    HasDerivWithinAt x (S.f (x t) + S.g (x t) (k (t, x t))) T t := by
  simpa [ControlAffineSystem.lieF, ControlAffineSystem.lieG, fderiv_id] using
    ControlAffineSystem.hasDerivWithinAt_output hx ht (b := id) differentiableAt_id

end

end TotalDerivativeTests
