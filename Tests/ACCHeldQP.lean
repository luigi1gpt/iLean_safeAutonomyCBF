module

import Examples.ACCHeldQP
import Mathlib.Tactic.NormNum

/-! # Regression for the ACC controller with the book's first sampling period -/

open Set Examples.ACC Examples.ACC.Book Examples.ACC.Held

noncomputable section

example : (problem (linear 1) 0 initial).IsOptimal (128 / 65, 16 / 65) ∧
    (problem (quadratic (1 / 50)) 0 initial).IsOptimal (128 / 65, 16 / 65) :=
  ⟨(first_optima _).1.mpr rfl, (first_optima _).2.mpr rfl⟩

example (α : ℕ → ℝ → ℝ) :
    (problem α 0 initial).cost (accel, slack) = 256 / 65 := by
  change accel ^ 2 + 1 * slack ^ 2 = _
  norm_num [accel, slack]

example (t : ℝ) (ht : t ∈ Icc 0 step) :
    0 ≤ gap δ (run t) ∧ 0 ≤ rel vp (run t) + gap δ (run t) ∧
      0 ≤ rel vp (run t) + 1 / 50 * (gap δ (run t)) ^ 2 := by
  obtain ⟨h, k⟩ := first_safe t ht
  rw [linear_region, one_mul] at h
  rw [quadratic_region] at k
  exact ⟨h.1, h.2, k.2⟩

/-- The same soft row does not restore feasibility at a short gap. -/
example : ¬ (problem (linear 1) step (vp + 5, δ + 5)).IsFeasible := by
  rw [linear_possible]
  norm_num [linearBound, rel, gap, vp, δ, limit]

end
