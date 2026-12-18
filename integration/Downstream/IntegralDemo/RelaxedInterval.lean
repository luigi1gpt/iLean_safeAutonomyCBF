module

import ILeanSafeAutonomyCBF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A tracking QP with a descending soft row

The reference −4 lies outside [−1,2]. With δ ≥ 1 − 2u and a penalty
of 1/2, the optimum is (0,1), an interior input with positive slack.
The example uses only the library entry point.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PointProblem

namespace IntegralDemo.RelaxedInterval

noncomputable section

def Q : PointProblem ℝ where
  hard := Icc (-1) 2
  residual u := -2 * u + 1
  effort u := ((u - (-4)) / 2) ^ 2
  weight := 1 / 2
  weight_nonneg := by norm_num

theorem finite_qp : Q.IsQuadraticProgram (Option Bool) :=
  isQuadraticProgram_relaxed_Icc (lo := -1) (hi := 2) (r := -4) (m := 2) (a := -2) (b := 1)
    rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem feasible_convex : Convex ℝ Q.feasibleSet := finite_qp.convex

theorem attained : Q.HasOptimum :=
  (hasOptimum_iff_relaxed_Icc (Q := Q) (lo := -1) (hi := 2) (r := -4) (m := 2) (a := -2)
    (b := 1) rfl (fun _ ↦ rfl) (fun _ ↦ rfl)).mpr (by norm_num)

theorem unique_pair : Q.HasUniqueOptimum :=
  (hasUniqueOptimum_iff_relaxed_Icc (Q := Q) (lo := -1) (hi := 2) (r := -4) (m := 2) (a := -2)
    (b := 1) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (by norm_num) (by norm_num [Q])).mpr (by norm_num)

theorem optimum_iff (z : ℝ × ℝ) : Q.IsOptimal z ↔ z = (0, 1) := by
  have ho : Q.IsOptimal (0, 1) := by
    refine ⟨by norm_num [Feasible, Q], ?_⟩
    rintro ⟨u, δ⟩ ⟨_, hs⟩
    change -2 * u + 1 ≤ δ at hs
    simp only [cost, Q]
    nlinarith only [hs, sq_nonneg u, sq_nonneg (δ - 1)]
  exact ⟨fun hz ↦ unique_pair.unique hz ho, by rintro rfl; exact ho⟩

theorem optimal_slack {z : ℝ × ℝ} (hz : Q.IsOptimal z) :
    z.2 = max 0 (-2 * z.1 + 1) :=
  hz.slack unique_pair.weight_pos

end
end IntegralDemo.RelaxedInterval
