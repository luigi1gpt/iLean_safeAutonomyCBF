module

import ILeanSafeAutonomyCBF.EventDriven.Program
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Event optimization with a nonzero optimum and a bounded input -/

open SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.EventDriven

namespace EventProgramTests

noncomputable section

def model : ControlAffineSystem ℝ ℝ where
  f _ := -1
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar (-2) 2).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

/-- The signed row is −b + min(u,2u). The model is at the target. -/
def problem (b : ℝ) : Program ℝ ℝ Unit where
  model := model
  y := 0
  target := 0
  ε := 1
  ε_pos := one_pos
  box := InputBox.scalar (-2) 2
  inputs_eq := rfl
  dir _ := 1
  R := ⟨-b, 0, 0, fun _ ↦ 1, fun _ ↦ 2⟩
  ordered _ := by norm_num
  p := 1
  p_pos := one_pos

theorem physical (b : ℝ) (u : Unit → ℝ) :
    command (problem b).dir u = u () := by
  simp [command, problem, smul_eq_mul]

theorem row_bound {b : ℝ} {u : Unit → ℝ} (h : 0 ≤ (problem b).R.row u) :
    b ≤ u () := by
  simp only [problem, Envelope.row, Robust.robustRow, add_zero, Fintype.sum_unique] at h
  have hmin : Robust.signedTerm 1 2 (u ()) ≤ 1 * u () :=
    Robust.signedTerm_le le_rfl (by norm_num)
  linarith

theorem feasible : (problem 1).point.Feasible (fun _ ↦ 1, 0) := by
  rw [Program.feasible_iff, physical]
  norm_num [problem, model, Envelope.row, Robust.robustRow, Robust.signedTerm, clfValue,
    lieF, lieG]

theorem optimum : (problem 1).point.IsOptimal (fun _ ↦ 1, 0) := by
  refine ⟨feasible, ?_⟩
  rintro ⟨v, δ⟩ hv
  have hv1 : 1 ≤ v () := row_bound ((Program.feasible_iff _ _ _).mp hv).2.1
  change ‖command (problem 1).dir (fun _ ↦ 1)‖ ^ 2 + 1 * (0 : ℝ) ^ 2 ≤
    ‖command (problem 1).dir v‖ ^ 2 + 1 * δ ^ 2
  rw [physical, physical, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  nlinarith [sq_nonneg δ]

theorem lifted_optimum : ∃ r, (problem 1).lifted.IsOptimal (((fun _ ↦ 1), r), 0) :=
  ((problem 1).lifted_optimal_iff _ _).mpr optimum

theorem fixed_hold {T : ℝ} (hT : 0 < T) (v : Unit → ℝ) (δ : ℝ)
    (hv : (problem 1).point.Feasible (v, δ)) :
    T ≤ (problem 1).integral T (fun _ ↦ command (problem 1).dir v) (fun _ ↦ δ) := by
  have h := (((problem 1).optimal_iff_const_integral hT _ _).mp optimum).2 v δ hv
  rw [((problem 1).integral_const T _ _).2] at h
  have hc : (problem 1).point.cost (fun _ ↦ 1, 0) = 1 := by
    norm_num [PointProblem.cost, Program.point, physical]
  rwa [hc, mul_one] at h

/-- At b=3, the hard row alone forces a command above the upper bound. -/
theorem infeasible : ¬ (problem 3).point.IsFeasible := by
  rw [Program.isFeasible_iff]
  rintro ⟨u, hu, hrow⟩
  rw [physical] at hu
  have hu2 : u () ≤ 2 := (InputBox.mem_scalar.mp hu).2
  linarith [row_bound hrow]

end

end EventProgramTests
