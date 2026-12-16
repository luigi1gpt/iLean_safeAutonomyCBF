module

import ILeanSafeAutonomyCBF.Foundations.QuadraticComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.NormNum

/-! # Checks for the quadratic gain of the ACC example -/

open Set SafeAutonomyCBF

namespace QuadraticComparisonTests

/-- A bounded class K range does not imply the global or signed conditions. -/
theorem gain_ranges :
    IsClassK (fun r ↦ 0.02 * r ^ 2) 200 ∧
    ¬ ClassKOn (fun r ↦ 0.02 * r ^ 2) (Ici 0) ∧
    ¬ ∀ r < (0 : ℝ), 0.02 * r ^ 2 ≤ 0 := by
  have hp : (0 : ℝ) < 0.02 := by norm_num
  exact ⟨isClassK_quadratic hp (by norm_num),
    fun h ↦ quadratic_not_lipschitzOn_ray hp h.lipschitz,
    fun h ↦ (quadratic_pos_of_neg hp neg_one_lt_zero).not_ge (h _ neg_one_lt_zero)⟩

/-- A nonconstant solution attaining equality at every time. -/
theorem reciprocal (d : ℝ) : ∀ t ∈ Icc 0 d, 0 ≤ (t + 1)⁻¹ := by
  refine nonneg_of_quadratic_deriv (p := 1) (y := fun t ↦ (t + 1)⁻¹)
    (v := fun t ↦ -1 / (t + 1) ^ 2) ?_ (by simp) ?_
  · intro t ht
    exact (((hasDerivAt_id' t).add_const 1).inv
      (add_pos_of_nonneg_of_pos ht.1 zero_lt_one).ne').hasDerivWithinAt
  · intro t _
    simp [neg_div, inv_pow]

/-- Two levels with distinct coefficients, including contact with zero at the start. -/
theorem two_levels {a d p q : ℝ} {b b' ψ ψ' : ℝ → ℝ}
    (hb : ∀ t ∈ Icc a d, HasDerivWithinAt b (b' t) (Icc a d) t)
    (hψ : ∀ t ∈ Icc a d, HasDerivWithinAt ψ (ψ' t) (Icc a d) t)
    (hb0 : 0 ≤ b a) (hψ0 : 0 ≤ ψ a)
    (he : ∀ t ∈ Icc a d, b' t + p * b t ^ 2 = ψ t)
    (hu : ∀ t ∈ Icc a d, 0 ≤ ψ' t + q * ψ t ^ 2) :
    ∀ t ∈ Icc a d, 0 ≤ b t ∧ 0 ≤ ψ t := by
  have h₂ := nonneg_of_quadratic_deriv hψ hψ0 hu
  have h₁ := nonneg_of_quadratic_deriv (p := p) hb hb0
    (fun t ht ↦ (h₂ t ht).trans_eq (he t ht).symm)
  exact fun t ht ↦ ⟨h₁ t ht, h₂ t ht⟩

end QuadraticComparisonTests
