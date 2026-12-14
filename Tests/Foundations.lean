module

import ILeanSafeAutonomyCBF.Dynamics.Trajectory
import ILeanSafeAutonomyCBF.Foundations.ExponentialBound

/-! # Trajectory restriction and scalar estimates without importing CBF or CLF -/

open Set SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → E} {x : ℝ → E} {t₀ t : ℝ}

example (hx : IsSolutionFrom F x t₀) : IsSolutionOn F x (Icc t₀ t) :=
  IsSolutionOn.mono (T := Ici t₀) hx Icc_subset_Ici_self

-- Zero decay rate recovers the non-increase estimate.
example {v v' : ℝ → ℝ} (hd : ∀ s ≥ t₀, HasDerivWithinAt v (v' s) (Ici t₀) s)
    (hle : ∀ s ≥ t₀, v' s ≤ 0) (ht : t₀ ≤ t) : v t ≤ v t₀ := by
  simpa using exp_bound_of_deriv (c := 0) hd (fun s hs ↦ by simpa using hle s hs) ht

-- Unit quadratic weights give the half-rate estimate with unit gain.
example {a b c d : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ Real.exp (-c * d) * b ^ 2) :
    a ≤ Real.exp (-(c / 2) * d) * b := by
  simpa using exp_bound_of_sq_bound (a := a) (c₃ := c) (d := d) hb
    zero_lt_one zero_lt_one (by simpa using h)

#print axioms IsSolutionOn.mono
#print axioms exp_bound_of_deriv
#print axioms exp_bound_of_sq_bound
