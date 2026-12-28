module

import all Tests.GapReset
import all Tests.Counterexamples.ForceJumpPath
import all Tests.Counterexamples.ForceJumpOpt
import ILeanSafeAutonomyCBF.EventDriven.GapContinuation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Force windows at zero gain error and with past innovations

Also check a physical window disjoint from the robust set. Merely
budgeting the original braking force would miss this case.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven
open Counterexamples.ForceJump

namespace GapMarginTests

noncomputable section

theorem excludes_all :
    (Q b₀).Reserve b₀ 1 0 ∧ (Q b₀).qp.IsFeasible ∧
    ¬ ((Q b₀).limited 5 (1 / 2)).IsFeasible := by
  refine ⟨budget _, ⟨(3, 5), ((original₀ _).mpr rfl).1⟩, ?_⟩
  rintro ⟨z, hz⟩
  obtain ⟨⟨hu, _⟩, hj⟩ := ((Q b₀).limited_feasible_iff _ _ _).mp hz
  rw [hard₀] at hu
  linarith [hu.2, (abs_le.mp hj).1]

theorem retained_optimum :
    ((Q b₀).limited 3 0).IsOptimal (3, 5) ∧ ((Q b₀).limited 3 0).HasUniqueOptimum := by
  have ho := (original₀ (3, 5)).mpr rfl
  exact ⟨(Q b₀).limited_optimal ho (by norm_num), ((Q b₀).limited_unique_iff _ _).mpr
    ((Q b₀).limited_of_previous ho.1.1 le_rfl)⟩

theorem unchanged_type (b u r : ℝ) :
    ((Q b).limited u r).IsQuadraticProgram (Option Bool) :=
  (Q b).limited_quadratic _ _

/-- With the actual update at 2 seconds, all feasible decisions in the
half-unit window, not just its minimizer, strictly restart. -/
theorem every_restart {z : ℝ × ℝ} (hf : ((Q (b₀ + 2)).limited 3 (1 / 2)).Feasible z) :
    GapReset.Inside (after z.1) (1 / 20) (1 / 20) := by
  have he : (H.resetData 2).sample (H.resetData 2).v
      (GapReset.update offsets₀ (driftSum innovation 1)) 3 = 0 := by
    change after 3 = 0
    rw [switched]
    norm_num
  apply (H.resetData 2).limited_restart (h := offsets₀) (δ := driftSum innovation 1)
    (base := 0) (K := 1 / 20) hf
  · rw [he]
    norm_num [Q, B]
  · rw [he]
    norm_num
  · change |1 - (1 - 2 / 40 : ℝ)| / 1 ≤ _
    norm_num
  · norm_num [Q, B]

open GapResetTests

/-- For a synchronized, current sample with exact gain, any nonnegative
radius fits the acceleration channel. No division by a gain error. -/
theorem matched_gain {r : ℝ} (hr : 0 ≤ r) :
    let D := { GapResetTests.car with σ₃ := 1 }
    ∀ w, |w - 3| ≤ r →
      |(D.sample D.v (GapReset.update 0 (D.sample D.v 0 3)) w).2| + 1 / 40 ≤ 1 / 20 := by
  intro D
  apply (D.synced_margin_iff 0 3 (1 / 20) (1 / 40) hr).mpr
  rw [show D.σ₃ = 1 from rfl, sub_self, abs_zero, zero_mul]
  exact mul_nonneg D.mass_pos.le (by norm_num)

/-- Exercise the cumulative estimate with a nonzero historical term.
The estimate is sharp at zero jump and at every nonnegative jump. -/
theorem with_history (w : ℝ) :
    |(GapResetTests.car.sample GapResetTests.car.v
      (GapReset.update corrected (driftSum d 2)) w).2| ≤ 1 / 1000 + 1 / 16500 * |w - 0| := by
  apply GapResetTests.car.cumulative_bound GapResetTests.first.2.2 _ _ w
  · norm_num [d, Finset.sum_range_succ]
  · norm_num [GapResetTests.car, Examples.ACCResistance.table]

end

end GapMarginTests
