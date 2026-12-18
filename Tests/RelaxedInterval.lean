module

import ILeanSafeAutonomyCBF.Optimization.RelaxedInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Active slack, singleton interval, reversed endpoints and zero penalty -/

open Set SafeAutonomyCBF SafeAutonomyCBF.PointProblem

namespace RelaxedIntervalChecks

noncomputable section

def tracking (lo hi w : ℝ) (hw : 0 ≤ w) : PointProblem ℝ where
  hard := Icc lo hi
  residual u := 1 * u + (-1)
  effort u := ((u - 4) / 2) ^ 2
  weight := w
  weight_nonneg := hw

theorem qp (lo hi : ℝ) :
    (tracking lo hi 1 zero_le_one).IsQuadraticProgram (Option Bool) :=
  isQuadraticProgram_relaxed_Icc (lo := lo) (hi := hi) (r := 4) (m := 2) (a := 1) (b := -1)
    rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

example : Convex ℝ (tracking 2 1 1 zero_le_one).feasibleSet := (qp 2 1).convex

theorem unique_iff (lo hi : ℝ) :
    (tracking lo hi 1 zero_le_one).HasUniqueOptimum ↔ lo ≤ hi :=
  hasUniqueOptimum_iff_relaxed_Icc (lo := lo) (hi := hi) (r := 4) (m := 2) (a := 1) (b := -1)
    rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (by norm_num) zero_lt_one

/-- Projection of 4 onto [0,4] would incur slack 3. The true optimum
trades off the positive slack and tracking cost. -/
theorem active (z : ℝ × ℝ) :
    (tracking 0 4 1 zero_le_one).IsOptimal z ↔ z = (8 / 5, 3 / 5) := by
  have ht : (tracking 0 4 1 zero_le_one).IsOptimal (8 / 5, 3 / 5) := by
    refine ⟨by norm_num [Feasible, tracking], ?_⟩
    rintro ⟨u, δ⟩ ⟨_, hs⟩
    change 1 * u + (-1) ≤ δ at hs
    simp only [cost, tracking]
    nlinarith only [hs, sq_nonneg (u - 8 / 5), sq_nonneg (δ - 3 / 5)]
  exact ⟨fun hz ↦ ((unique_iff 0 4).mpr (by norm_num)).unique hz ht, by rintro rfl; exact ht⟩

example : (tracking 2 2 1 zero_le_one).HasUniqueOptimum := (unique_iff 2 2).mpr le_rfl

example : ¬ (tracking 2 1 1 zero_le_one).HasUniqueOptimum := by
  rw [unique_iff]
  norm_num

theorem attained_iff (lo hi : ℝ) :
    (tracking lo hi 0 le_rfl).HasOptimum ↔ lo ≤ hi :=
  hasOptimum_iff_relaxed_Icc (lo := lo) (hi := hi) (r := 4) (m := 2) (a := 1) (b := -1)
    rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

example : ¬ (tracking 2 1 0 le_rfl).HasOptimum := by
  rw [attained_iff]
  norm_num

/-- Even when the input is forced, indifference to slack precludes uniqueness. -/
example : (tracking 2 2 0 le_rfl).HasOptimum ∧ ¬ (tracking 2 2 0 le_rfl).HasUniqueOptimum :=
  ⟨(attained_iff 2 2).mpr le_rfl, fun h ↦ lt_irrefl (0 : ℝ) h.weight_pos⟩

end
end RelaxedIntervalChecks
