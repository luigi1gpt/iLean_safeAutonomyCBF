module

import all Tests.Counterexamples.HOCBF
import ILeanSafeAutonomyCBF.Dynamics.Trajectory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Global orbits for the strengthened version of counterexample 37

After shifting the position by one, the closed loop is a damped oscillator.
The report's orbit and a second orbit with strictly positive initial levels
both violate the barrier at one quarter of the oscillation period.
-/

open Set Real SafeAutonomyCBF
open HOCBFCounterexample (b)

namespace HOCBFOrbit

noncomputable section

def F (w : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (w.2.2, -4 * w.2.1 - 2 * w.2.2 - 4)

/-- The initial position is 3 and the initial velocity is −4 − c. -/
def orbit (c t : ℝ) : ℝ × ℝ :=
  (exp (-t) * (4 * cos (√3 * t) - c * (sin (√3 * t) / √3)) - 1,
   exp (-t) * ((-4 - c) * cos (√3 * t) + (c - 12) * (sin (√3 * t) / √3)))

/-- The orbit from page 12 of the audit report. -/
def path : ℝ → ℝ × ℝ := orbit 4

theorem initial : path 0 = (3, -8) := by
  norm_num [path, orbit]

theorem orbit_solution (c : ℝ) : IsSolutionFrom F (orbit c) 0 := by
  intro t _
  have hr : 0 < √3 := by positivity
  have ht := hasDerivAt_id' t
  have he := ht.neg.exp
  have hw := ht.const_mul (√3)
  have hs := hw.sin.div_const (√3)
  have hq := (he.mul ((hw.cos.const_mul 4).sub (hs.const_mul c))).sub_const 1
  have hv := he.mul ((hw.cos.const_mul (-4 - c)).add (hs.const_mul (c - 12)))
  convert! (hq.prodMk hv).hasDerivWithinAt (s := Ici 0) using 1
  ext <;> dsimp [F, orbit] <;> field_simp <;> ring_nf <;>
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> ring

theorem solution : IsSolutionFrom F path 0 := orbit_solution 4

def τ : ℝ := π / (2 * √3)

theorem time_pos : 0 < τ := by
  unfold τ
  positivity

theorem time_lt : τ < 1 := by
  have h : 1.6 < √3 := by
    nlinarith [sqrt_nonneg 3, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [τ, div_lt_one (by positivity)]
  linarith [pi_lt_d2]

theorem orbit_negative {c : ℝ} (hc : 3 ≤ c) : b (τ, orbit c τ) < 0 := by
  have hr : 0 < √3 := by positivity
  have hr' : √3 < 2 := by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hphase : √3 * τ = π / 2 := by
    unfold τ
    field_simp
  have hcancel : exp τ * exp (-τ) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hvalue : b (τ, orbit c τ) = exp τ * (τ - 1) - c / √3 + 2 - τ := by
    dsimp [b, orbit]
    rw [hphase, cos_pi_div_two, sin_pi_div_two]
    linear_combination -(c / √3) * hcancel
  rw [hvalue]
  have hs : 1 < c / √3 := (lt_div_iff₀ hr).mpr (by linarith)
  have hex : 1 ≤ exp τ := by linarith [add_one_le_exp τ, time_pos]
  linarith [mul_le_mul_of_nonpos_right hex (sub_nonpos.mpr time_lt.le)]

theorem barrier_negative : b (τ, path τ) < 0 := orbit_negative (c := 4) (by norm_num)

/-- A perturbation into the interior of the two initial constraints. -/
def strictPath : ℝ → ℝ × ℝ := orbit 3

theorem strict_initial : strictPath 0 = (3, -7) := by
  norm_num [strictPath, orbit]

theorem strict_solution : IsSolutionFrom F strictPath 0 := orbit_solution 3

theorem strict_negative : b (τ, strictPath τ) < 0 := orbit_negative (c := 3) le_rfl

end
end HOCBFOrbit
