module

public import Examples.RobotDiskRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Section 5.2.6. A stationary optimum on the near safety circle

At zero speed the disk rows do not depend on the turn rate. The near
disk rules out positive acceleration. Braking increases the necessary
CLF slack, and a pure turn raises effort without reducing that slack.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.Learning

namespace Examples.RobotDisks

@[expose] public noncomputable section

def trap := axis 15 0

theorem trap_safe : Safe trap := safe_axis 15 0 le_rfl (by norm_num)

theorem trap_initial : ({ O with initial := trap } : Online Unit State Input Bool).InitialOK () :=
  fun j ↦ ⟨show 0 < 2 by decide, axis_levels 15 0 (O.τ.tick 0)
    le_rfl (by norm_num) (by norm_num) j⟩

theorem trap_field : S.f trap + S.g trap (0 : Input) = 0 := by
  rw [dynamics]
  simp [flow, trap, axis]

private theorem trap_far (t : ℝ) (u : Input) (hu : u 1 ∈ Icc (-0.5) 0) :
    0 ≤ O.value () true (t, trap) u := by
  have hr : Unicycle.radius (geo true 0 trap) ≠ 0 := by
    have h := trap_safe.1 true
    rw [b, Unicycle.margin] at h
    linarith
  have hf : 0 ≤ O.value () true (t, trap) !₂[0, u 1] :=
    far_row 15 0 t (u 1) le_rfl (by norm_num) hu
  rw [full_row hr] at hf ⊢
  simpa [trap, axis] using hf

/-- The two HOCBF rows and the relaxed CLF at the stationary state. -/
theorem stopped_feasible_iff (t : ℝ) (z : Input × ℝ) :
    (O.problem () (t, trap)).Feasible z ↔
      z.1 ∈ S.inputs ∧ z.1 1 ≤ 0 ∧ 22.5 - 3 * z.1 1 ≤ z.2 := by
  have near : O.value () false (t, trap) z.1 = -z.1 1 := by
    rw [trap, axis_row _ _ _ le_rfl]
    ring
  have soft : S.clfValue O.V O.rate trap z.1 = 22.5 - 3 * z.1 1 := by
    rw [trap, clf_axis]
    ring
  rw [Online.feasible_iff]
  change (z.1 ∈ S.inputs ∧ (∀ j, 0 ≤ O.value () j (t, trap) z.1) ∧
    S.clfValue O.V O.rate trap z.1 ≤ z.2) ↔ _
  rw [soft]
  constructor
  · rintro ⟨hu, hh, hv⟩
    exact ⟨hu, neg_nonneg.mp (near ▸ hh false), hv⟩
  · rintro ⟨hu, ha, hv⟩
    refine ⟨hu, ?_, hv⟩
    intro j
    cases j
    · rw [near, neg_nonneg]
      exact ha
    · exact trap_far t z.1 ⟨((inputs z.1).mp hu).2.1, ha⟩

/-- A feasible turn produces a nonzero angular velocity at the same state. -/
theorem trap_turn (t : ℝ) :
    (O.problem () (t, trap)).Feasible (!₂[0.2, 0], 22.5) ∧
    S.f trap + S.g trap !₂[0.2, 0] = (0, 0, 0.2, 0) := by
  constructor
  · rw [stopped_feasible_iff, inputs]
    norm_num
  · rw [dynamics]
    simp [flow, trap, axis]

private theorem stopped_slack {t : ℝ} {z : Input × ℝ}
    (h : (O.problem () (t, trap)).Feasible z) : 22.5 ≤ z.2 := by
  obtain ⟨_, ha, hv⟩ := (stopped_feasible_iff _ _).mp h
  linarith

/-- Both the control and the slack of the optimal decision are unique. -/
theorem stopped_optimal (t : ℝ) (z : Input × ℝ) :
    (O.problem () (t, trap)).IsOptimal z ↔ z = (0, 22.5) := by
  have hf : (O.problem () (t, trap)).Feasible (0, 22.5) := by
    rw [stopped_feasible_iff, inputs]
    norm_num
  constructor
  · intro h
    have hs := stopped_slack h.1
    have hc := h.2 _ hf
    change ‖z.1‖ ^ 2 + 1 * z.2 ^ 2 ≤ ‖(0 : Input)‖ ^ 2 + 1 * 22.5 ^ 2 at hc
    rw [norm_zero] at hc
    have hδ : z.2 = 22.5 := by
      apply le_antisymm _ hs
      exact le_of_sq_le_sq (by linarith [sq_nonneg ‖z.1‖]) (by norm_num)
    rw [hδ] at hc
    exact Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith [sq_nonneg ‖z.1‖]))) hδ
  · rintro rfl
    refine ⟨hf, fun w hw ↦ ?_⟩
    have hs := stopped_slack hw
    change ‖(0 : Input)‖ ^ 2 + 1 * 22.5 ^ 2 ≤ ‖w.1‖ ^ 2 + 1 * w.2 ^ 2
    rw [norm_zero, one_mul, one_mul]
    exact add_le_add (by simp)
      (pow_le_pow_left₀ (by norm_num) hs 2)

end

end Examples.RobotDisks
