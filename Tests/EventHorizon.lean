module

import all Tests.EventProgram
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Holding an event decision versus enforcing the CLF throughout (7.17) -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven EventProgramTests

namespace EventHorizonTests

noncomputable section

abbrev Q := problem 1

theorem clf (z v : ℝ) :
    Q.model.clfValue (fun x ↦ ‖x - Q.target‖ ^ 2) Q.ε z v = 2 * z * (v - 1) + z ^ 2 := by
  have hv : HasDerivAt (fun x : ℝ ↦ ‖x - Q.target‖ ^ 2) (2 * z) z := by
    simpa [Q, problem, Real.norm_eq_abs, sq_abs] using! (hasDerivAt_id' z).pow 2
  rw [clfValue, lieF, lieG, hv.hasFDerivAt.fderiv]
  simp [Q, problem, model, Real.norm_eq_abs, sq_abs]
  ring

theorem moving : IsJointRunOn (field model) Q.model (fun _ ↦ command Q.dir (fun _ ↦ 2))
    id id (Icc 0 1) := by
  rw [show command Q.dir (fun _ ↦ 2) = 2 from physical _ _]
  refine ⟨fun t _ ↦ InputBox.mem_scalar.mpr (by norm_num), ?_, ?_⟩
  · intro t _
    simpa [field, model, show (-1 : ℝ) + 2 = 1 by norm_num] using
      (hasDerivAt_id t).hasDerivWithinAt (s := Icc 0 1)
  · intro t _
    simpa [Q, problem, closedLoop, model, show (-1 : ℝ) + 2 = 1 by norm_num] using
      (hasDerivAt_id t).hasDerivWithinAt (s := Icc 0 1)

/-- At the event zero slack suffices. At time 1 the same CLF needs slack 3. -/
theorem start_only : Q.point.Feasible (fun _ ↦ 2, 0) ∧
    ¬ Q.FeasibleOn 1 (field model) 0 id id (fun _ ↦ 2) (fun _ ↦ 0) := by
  constructor
  · rw [Program.feasible_iff, clf, show command Q.dir (fun _ ↦ 2) = 2 from physical _ _]
    norm_num [Q, problem, model, Robust.robustRow, Robust.signedTerm, Envelope.row]
  · intro h
    have bad := h.relaxed 1 ⟨zero_le_one, le_rfl⟩
    rw [clf, show command Q.dir (fun _ ↦ 2) = 2 from physical _ _] at bad
    norm_num at bad

theorem varying_slack :
    Q.FeasibleOn 1 (field model) 0 id id (fun _ ↦ 2) (fun t ↦ 2 * t + t ^ 2) := by
  refine ⟨one_pos, rfl, rfl, moving, (Q.feasible_iff _ _ |>.mp start_only.1).2.1, ?_⟩
  intro t _
  rw [clf, show command Q.dir (fun _ ↦ 2) = 2 from physical _ _]
  norm_num

theorem single_lift : ∃ r, ∀ t ∈ Icc (0 : ℝ) 1,
    ({ Q with y := t } : Program ℝ ℝ Unit).lifted.Feasible (((fun _ ↦ 2), r), 2 * t + t ^ 2) :=
  (Q.feasibleOn_iff one_pos rfl rfl moving).mp varying_slack

/-- In this model the static optimum stays at the target and is optimal even
against arbitrary integrable slack profiles over the same hold. -/
theorem rest_optimal : Q.IsOptimalOn 1 (field model) 0 (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 1) (fun _ ↦ 0) := by
  obtain ⟨hu, hr, hc⟩ := (Q.feasible_iff _ _).mp feasible
  refine ⟨⟨one_pos, rfl, rfl, ⟨fun _ _ ↦ hu, ?_, ?_⟩, hr, fun _ _ ↦ hc⟩,
    (Q.integral_const 1 _ _).1, ?_⟩
  · intro t _
    rw [show command Q.dir (fun _ ↦ 1) = 1 from physical _ _]
    simpa [field, model] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Icc 0 1)
  · intro t _
    rw [show command Q.dir (fun _ ↦ 1) = 1 from physical _ _]
    simpa [Q, problem, closedLoop, model] using
      (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Icc 0 1)
  · intro x y v η h hi
    apply intervalIntegral.integral_mono_on zero_le_one (Q.integral_const 1 _ _).1 hi
    intro t ht
    have hv := row_bound (b := 1) h.robust
    change ‖command Q.dir (fun _ ↦ 1)‖ ^ 2 + Q.p * (0 : ℝ) ^ 2 ≤
      ‖command Q.dir v‖ ^ 2 + Q.p * η t ^ 2
    rw [show command Q.dir v = v () from physical _ _,
      show command Q.dir (fun _ ↦ 1) = 1 from physical _ _, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    have hp : Q.p = 1 := rfl
    rw [hp]
    nlinarith [sq_nonneg (η t)]

end

end EventHorizonTests
