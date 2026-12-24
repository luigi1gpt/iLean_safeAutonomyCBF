module

import Examples.PACBFACC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 124 with the full frozen PACBF program

Both initial commands include the tracking slacks. The old force alone
excludes the entire decision after time zero, regardless of the state.
The corrected force also has a nominal fixed-gain HOCBF certificate on
a speed strip. These are feasibility tests, with no optimality claim.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel output)
open Examples.ACCResistance (table Model gains step)
open Examples.PACBFForce Examples.PACBFACC
open Examples.PACBFVehicle (S A D)

namespace PACBFSample

noncomputable section

theorem initial_levels :
    psi S A D 1 (start, 1 / 10) = 289 / 100 ∧
    RobustGap.level 2 (gap table.l₀ start) (rel table.vp start) (1 / 10) = 89 / 100 ∧
    RobustGap.level 4 (gap table.l₀ start) (rel table.vp start) (1 / 10) = -(111 / 100) := by
  rw [Examples.PACBFVehicle.first]
  norm_num [RobustGap.level, rel, gap, start, table]

theorem corrected_mem (t : ℝ) : corrected ∈ (limits.box.atTime t).inputs := by
  rw [Examples.PACBFForce.mem_iff, corrected_eq]
  norm_num [table]
  linarith [(cd_bounds t).1]

/-- The obstruction persists even if the later state, penalty, slacks
and both disturbance budgets are changed. -/
theorem rejected {t : ℝ} (ht : 0 < t) (ρ σ η : ℝ) (x : ℝ × ℝ) (p : ℝ)
    (z : Cmd) (hu : z.1.1 = onset) : ¬(point limits t ρ σ η x p).Feasible z := by
  rw [point, RobustGap.feasible_iff]
  intro hz
  have hl := hz.1.1
  have hc : cd t < 37 / 100 := by
    rw [cd, max_eq_left ht.le]
    exact max_lt (by norm_num) (by linarith)
  rw [hu, onset_eq, ForceBounds.lower] at hl
  change -cd t * 1650 * (981 / 100) ≤ _ at hl
  linarith

theorem full_sample (η : ℝ) :
    (point limits 0 2 (9 / 20) η start (1 / 10)).Feasible (command start onset) ∧
    (point limits 0 2 (9 / 20) η start (1 / 10)).Feasible (command start corrected) ∧
    (∀ t : ℝ, 0 < t → ∀ x p, ¬(point limits t 2 (9 / 20) η x p).Feasible
      (command start onset)) ∧ limits.Holds 0 step corrected := by
  rw [command_iff, command_iff]
  refine ⟨⟨onset_allowed, ?_⟩, ⟨corrected_mem 0, ?_⟩,
    fun _ ht x p ↦ rejected ht _ _ _ x p _ rfl, corrected_allowed⟩
  all_goals
    rw [Model.acceleration, ← table.moving_eq (by norm_num [start] : 0 < start.1)]
    norm_num [onset_eq, corrected_eq, RobustGap.row, RobustGap.level,
      rel, gap, start, Model.movingResistance, table]

/-- In the nominal program the fixed choice ν = 0, r = 1 reduces to
the Chapter 4 row. The first-level condition controls the terminal term. -/
theorem nominal_fixed (x : ℝ × ℝ) (hv : 0 < x.1) (hmax : x.1 ≤ 30)
    (h₁ : 0 ≤ rel table.vp x + 1 / 10 * gap table.l₀ x) (t η : ℝ) :
    (point limits t 0 0 η x (1 / 10)).Feasible (command x corrected) ∧
    corrected ∈ table.system.hocbfInputs (output table.l₀) (gains (1 / 10) 1) 2 (t, x) := by
  have hrow : 0 ≤ value S A D (x, 1 / 10) 1 (corrected, 0) := by
    rw [Examples.PACBFVehicle.exact_value _ _ _ hv]
    have hdrag := table.resistance_pos hv
    norm_num [rel, table, Model.acceleration, corrected_eq] at h₁ hdrag ⊢
    linarith
  constructor
  · rw [point_iff _ _ _ _ _ _ _ hv]
    refine ⟨corrected_mem t, (Examples.PACBFVehicle.decisions_iff _ _ _).mpr ?_,
      zero_le_one, ?_, fun _ ↦ le_rfl⟩
    · norm_num [command]
    · simpa only [command, mul_zero, add_zero] using hrow
  · refine ⟨static_of_mem (corrected_mem t), ?_⟩
    rw [Examples.PACBFVehicle.frozen_eq _ t _ _ hv] at hrow
    exact hrow

end

end PACBFSample
