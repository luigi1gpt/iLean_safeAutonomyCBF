module

public import ILeanSafeAutonomyCBF.Foundations.Nonnegative

set_option linter.style.header false

/-! # Nonnegativity for the time-dependent weights of (6.6)

The index `j` denotes the pair of book indices ψⱼ and pⱼ₊₁. Each lower
level has a derivative on the given solution interval. The terminal level
and the weights themselves need no separate regularity here.
-/

public section

open Set

namespace SafeAutonomyCBF.PACBF

/-- A nonnegative weight can switch between zero and positive values.
The gain sign at negative arguments controls every possible excursion. -/
theorem weighted_nonneg {a b : ℝ} {y p dy α : ℝ → ℝ}
    (hinit : 0 ≤ y a)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt y (dy t) (Icc a b) t)
    (hα : ∀ r : ℝ, r < 0 → α r ≤ 0)
    (hp : ∀ t ∈ Icc a b, 0 ≤ p t)
    (htop : ∀ t ∈ Icc a b, 0 ≤ dy t + p t * α (y t)) :
    ∀ t ∈ Icc a b, 0 ≤ y t := by
  refine nonneg_of_deriv_nonneg_of_neg_on hinit hd ?_
  intro t ht hy
  exact (htop t ht).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (hp t ht) (hα _ hy)))

/-- Backward propagation from the actual last inequality of (6.6).
The initial conditions cover precisely the levels below the last one. -/
theorem weightedChain_nonneg {m : ℕ} {a b : ℝ} {y p dy α : ℕ → ℝ → ℝ}
    (hinit : ∀ j < m, 0 ≤ y j a)
    (hd : ∀ j < m, ∀ t ∈ Icc a b, HasDerivWithinAt (y j) (dy j t) (Icc a b) t)
    (hα : ∀ j < m, ∀ r : ℝ, r < 0 → α j r ≤ 0)
    (hp : ∀ j < m, ∀ t ∈ Icc a b, 0 ≤ p j t)
    (hstep : ∀ j < m, ∀ t ∈ Icc a b, y (j + 1) t = dy j t + p j t * α j (y j t))
    (htop : ∀ t ∈ Icc a b, 0 ≤ y m t) :
    ∀ j < m, ∀ t ∈ Icc a b, 0 ≤ y j t := by
  intro j hj
  have hle := hj.le
  clear hj
  induction hle using Nat.decreasingInduction with
  | self => exact htop
  | of_succ i hi ih =>
    refine weighted_nonneg (hinit i hi) (hd i hi) (hα i hi) (hp i hi) ?_
    intro t ht
    rw [← hstep i hi t ht]
    exact ih t ht

end SafeAutonomyCBF.PACBF
