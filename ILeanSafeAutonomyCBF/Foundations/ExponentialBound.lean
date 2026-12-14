module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.style.header false

/-! # Exponential estimates for scalar differential and quadratic inequalities -/

public section

open Set

namespace SafeAutonomyCBF

variable {t₀ : ℝ}

/-- Integrating factor on a closed ray. Only the right derivative is needed at t₀. -/
theorem exp_bound_of_deriv {v v' : ℝ → ℝ} {c t : ℝ}
    (hd : ∀ s ≥ t₀, HasDerivWithinAt v (v' s) (Ici t₀) s)
    (hle : ∀ s ≥ t₀, v' s + c * v s ≤ 0) (ht : t₀ ≤ t) :
    v t ≤ Real.exp (-c * (t - t₀)) * v t₀ := by
  let w := fun s ↦ Real.exp (c * (s - t₀)) * v s
  let w' := fun s ↦ Real.exp (c * (s - t₀)) * (v' s + c * v s)
  have hw (s : ℝ) (hs : t₀ ≤ s) : HasDerivWithinAt w (w' s) (Ici t₀) s := by
    have he := (((hasDerivAt_id' s).sub_const t₀).const_mul c).exp
    simpa only [w, w', Pi.mul_def, mul_one, mul_add, mul_assoc, add_comm]
      using he.hasDerivWithinAt.mul (hd s hs)
  have hanti : AntitoneOn w (Ici t₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := w') (convex_Ici t₀)
      (fun s hs ↦ (hw s hs).continuousWithinAt)
      (fun s hs ↦ (hw s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hle s (interior_subset hs)))
  rw [neg_mul, Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
  simpa [w] using hanti self_mem_Ici ht ht

/-- Taking square roots of a quadratic estimate halves the decay rate. -/
theorem exp_bound_of_sq_bound {a b c₁ c₂ c₃ d : ℝ} (hb : 0 ≤ b)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂)
    (h : c₁ * a ^ 2 ≤ Real.exp (-c₃ * d) * (c₂ * b ^ 2)) :
    a ≤ Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / 2) * d) * b := by
  refine le_of_sq_le_sq ?_ (mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hb)
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos h₂ h₁).le, ← neg_div,
    div_mul_eq_mul_div (-c₃), Real.exp_half, Real.sq_sqrt (Real.exp_pos _).le,
    div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' h₁, mul_comm c₂, mul_assoc]
  exact h

end SafeAutonomyCBF
