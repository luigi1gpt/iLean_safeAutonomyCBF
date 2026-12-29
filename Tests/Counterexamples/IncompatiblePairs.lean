module

import Examples.DoubleIntegrator
import ILeanSafeAutonomyCBF.EventDriven.Compatibility
import ILeanSafeAutonomyCBF.EventDriven.HighChain
import Mathlib.Tactic.NormNum

/-!
# Counterexample 165: two individually realizable relative states

Both double integrators under the same zero acceleration satisfy the
physical HOCBF inequalities. Their implied absolute ego positions differ.
This tests the inference of a common projection, not the conditional
safety theorem for already supplied pair trajectories.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open Examples.DoubleIntegrator

namespace Counterexamples.IncompatiblePairs

noncomputable section

abbrev State := ℝ × ℝ
def F := integrator.closedLoop (fun _ ↦ 0)
def y (i : Bool) (_ : ℝ) : State := (if i then 1 else 0, 0)
def d (_ : Bool) (_ : ℝ) : State := (4, 0)

theorem stationary (x : ℝ) (I : Set ℝ) :
    IsSolutionOn F (fun _ ↦ (x, 0)) I := by
  intro t _
  rw [show F (t, (x, 0)) = 0 by simp [F, ControlAffineSystem.closedLoop, integrator]]
  exact (hasDerivAt_const t (x, (0 : ℝ))).hasDerivWithinAt

theorem relative_run (i : Bool) :
    IsJointRunOn (field integrator) integrator (fun _ ↦ 0) (d i) (d i) univ :=
  ⟨fun _ _ ↦ mem_univ _, stationary 4 _, stationary 4 _⟩

theorem output_degree : HasInputDegreeOn (field integrator) Prod.fst univ 2 :=
  hasInputDegreeOn_field_iff.mpr position_degree

theorem levels (i : Bool) (T : Set ℝ) (k : ℕ) :
    physicalLevel (Prod.fst ∘ d i) (fun _ ↦ id) T k = fun _ ↦ 4 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [physicalLevel, ih]
    simp

theorem positive (i : Bool) (T : Set ℝ) (k : ℕ) (t : ℝ) :
    0 < physicalLevel (Prod.fst ∘ d i) (fun _ ↦ id) T k t := by
  rw [levels]
  norm_num

/-- Each pair alone admits a genuine ego solution under that same input. -/
theorem separately (i : Bool) :
    IsSolutionOn F (y i) univ ∧
    ∃ z, IsSolutionOn F z univ ∧ ∀ t, d i t = z t - y i t := by
  refine ⟨stationary _ _, fun t ↦ d i t + y i t, ?_, fun t ↦ (add_sub_cancel_right _ _).symm⟩
  have h : (fun t ↦ d i t + y i t) =
      (fun _ : ℝ ↦ ((4 : ℝ) + (if i then 1 else 0), (0 : ℝ))) := by
    funext t
    simp [d, y, Prod.mk_add_mk]
  rw [h]
  exact stationary _ _

theorem different (t : ℝ) :
    d false t + y false t = (4, 0) ∧ d true t + y true t = (5, 0) := by
  norm_num [d, y, Prod.mk_add_mk]

/-- Even a single observation time is sufficient to reject a common ego. -/
theorem impossible {I : Set ℝ} (hI : I.Nonempty) :
    ¬ ∃ z, IsRelativeOn d y z I := by
  obtain ⟨t, ht⟩ := hI
  rw [exists_relative_iff]
  intro h
  have he := h false true t ht
  rw [(different t).1, (different t).2] at he
  norm_num at he

theorem counterexample165 :
    HasInputDegreeOn (field integrator) Prod.fst univ 2 ∧
    (∀ i, IsJointRunOn (field integrator) integrator (fun _ ↦ 0) (d i) (d i) univ) ∧
    (∀ i, IsSolutionOn F (y i) univ ∧
      ∃ z, IsSolutionOn F z univ ∧ ∀ t, d i t = z t - y i t) ∧
    (∀ i T, ∀ k ≤ 2, ∀ t, physicalLevel (Prod.fst ∘ d i) (fun _ ↦ id) T k t = 4 ∧
      0 < physicalLevel (Prod.fst ∘ d i) (fun _ ↦ id) T k t) ∧
    (∀ t, d false t + y false t = (4, 0) ∧ d true t + y true t = (5, 0)) ∧
    (∀ I : Set ℝ, I.Nonempty → ¬ ∃ z, IsRelativeOn d y z I) :=
  ⟨output_degree, relative_run, separately, fun i T k _ t ↦
    ⟨congrFun (levels i T k) t, positive i T k t⟩, different, fun _ hI ↦ impossible hI⟩

end

end Counterexamples.IncompatiblePairs
