module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The order of the endpoints matters in RCLF-003 and RCLF-006

Counterexample 25 uses the trajectory and parameters from the Chapter 2 audit.
The solution and the zero slack bound hold on the entire nonnegative ray.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.SingleIntegrator

namespace ReversedInterval

noncomputable section

def x (s : ℝ) : ℝ := Real.exp (-s)

/-- With u = -x, the quadratic CLF decreases at rate 2, hence also at rate 1. -/
theorem along :
    integrator.RelaxedAlong quadratic 1 (fun p ↦ -p.2) x 0 (Ici 0) := by
  refine ⟨quadratic_clf.smooth, zero_lt_one, ?_, fun _ _ ↦ mem_univ _, ?_⟩
  · intro s _
    simpa [x, integrator, closedLoop] using!
      (hasDerivAt_id' s).neg.exp.hasDerivWithinAt (s := Ici 0)
  · intro s _
    change integrator.clfValue quadratic 1 (x s) (-x s) ≤ 0
    have h := (neg_clf_input (x s)).2
    unfold clfValue at h ⊢
    linarith only [h, show 0 ≤ quadratic (x s) from sq_nonneg _]

/-- The right side of RCLF-003 at c = 1 and M = 0. -/
def bound (a t : ℝ) : ℝ :=
  Real.exp (-(1 : ℝ) * (t - a)) * quadratic (x a) +
    0 / 1 * (1 - Real.exp (-(1 : ℝ) * (t - a)))

theorem lower (s : ℝ) : 1 * ‖x s - 0‖ ^ 2 ≤ quadratic (x s) := by
  simpa only [sub_zero] using quadratic_clf.lower (x s)

/-- The two actual library estimates, including the singleton case. -/
theorem forward {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    quadratic (x t) ≤ bound a t ∧ ‖x t - 0‖ ≤ Real.sqrt (bound a t / 1) := by
  have hI : Icc a t ⊆ Ici 0 := fun _ hs ↦ ha.trans hs.1
  have hδ : ∀ s ∈ Icc a t, (0 : ℝ → ℝ) s ≤ 0 := fun _ _ ↦ le_rfl
  exact ⟨along.value_le hat hI hδ, along.error_le hat hI hδ zero_lt_one (lower t)⟩

example : quadratic (x 1) ≤ bound 0 1 ∧ ‖x 1 - 0‖ ≤ Real.sqrt (bound 0 1 / 1) :=
  forward le_rfl zero_le_one

example : quadratic (x 1) ≤ bound 1 1 ∧ ‖x 1 - 0‖ ≤ Real.sqrt (bound 1 1 / 1) :=
  forward zero_le_one le_rfl

theorem reverse_bound : bound 1 0 = Real.exp (-1) := by
  simp only [bound, quadratic, x, sq, ← Real.exp_add, zero_div, zero_mul, add_zero]
  norm_num

/-- Both endpoints belong to the time domain. Dropping only the ordering
hypothesis leaves all the other premises true, but both conclusions false. -/
theorem reverse_fails :
    integrator.RelaxedAlong quadratic 1 (fun p ↦ -p.2) x 0 (Ici 0) ∧
    (1 : ℝ) ∈ Ici 0 ∧ (0 : ℝ) ∈ Ici 0 ∧
    Icc (1 : ℝ) 0 = ∅ ∧ Icc (1 : ℝ) 0 ⊆ Ici 0 ∧
    (∀ s ∈ Icc (1 : ℝ) 0, (0 : ℝ → ℝ) s ≤ 0) ∧
    1 * ‖x 0 - 0‖ ^ 2 ≤ quadratic (x 0) ∧
    ¬ quadratic (x 0) ≤ bound 1 0 ∧
    ¬ ‖x 0 - 0‖ ≤ Real.sqrt (bound 1 0 / 1) := by
  have empty : Icc (1 : ℝ) 0 = ∅ := Icc_eq_empty_of_lt zero_lt_one
  have hlt : bound 1 0 < 1 := by
    rw [reverse_bound, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr zero_lt_one
  refine ⟨along, zero_le_one, le_rfl, empty, by rw [empty]; exact empty_subset _, fun _ _ ↦ le_rfl,
    lower 0, ?_, ?_⟩
  · simpa [x, quadratic] using hlt.not_ge
  · have hs : Real.sqrt (bound 1 0 / 1) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hlt)
    simpa [x] using hs.not_ge

end

end ReversedInterval
