module

import all Tests.Counterexamples.IncompatiblePairs
import Examples.DoubleIntegrator
import ILeanSafeAutonomyCBF.EventDriven.Compatibility
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum

/-! Positive and boundary checks for the shared projection criterion. -/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven Examples.DoubleIntegrator
open Counterexamples.IncompatiblePairs

namespace RelativeChecks

noncomputable section

/-- Changing the second relative position from four to three repairs the data. -/
def fixed (i : Bool) (_ : ℝ) : State := (if i then 3 else 4, 0)

theorem repaired (I : Set ℝ) : IsRelativeOn fixed y (fun _ ↦ (4, 0)) I := by
  rintro (_ | _) t _
  all_goals norm_num [fixed, y, Prod.mk_sub_mk]

theorem anchor (I : Set ℝ) (j : Bool) :
    IsRelativeOn fixed y (fun t ↦ fixed j t + y j t) I :=
  (repaired I).consistent.relative j

theorem physical (I : Set ℝ) :
    ∃ z, IsRelativeOn fixed y z I ∧ IsSolutionOn F z I := by
  apply (exists_relative_solution_iff fixed y I F false).mpr
  refine ⟨(repaired I).consistent, ?_⟩
  have h : (fun t ↦ fixed false t + y false t) = fun _ : ℝ ↦ ((4 : ℝ), (0 : ℝ)) := by
    funext t
    norm_num [fixed, y, Prod.mk_add_mk]
  rw [h]
  exact stationary 4 I

theorem only_on_domain {z : ℝ → State} {I : Set ℝ} (hz : IsRelativeOn fixed y z I) :
    EqOn z (fun _ ↦ (4, 0)) I :=
  hz.unique (repaired I)

theorem empty_time (z : ℝ → State) : IsRelativeOn d y z ∅ :=
  fun _ _ ht ↦ ht.elim

/-- With no neighbors the state cannot be identified, even over all time. -/
theorem empty_family (e w : Empty → ℝ → State) :
    (∃ z, IsRelativeOn e w z univ) ∧
    ∃ z z', IsRelativeOn e w z univ ∧ IsRelativeOn e w z' univ ∧ ¬ EqOn z z' univ := by
  refine ⟨(exists_relative_iff e w univ).mpr (fun i ↦ i.elim),
    fun _ ↦ (4, 0), fun _ ↦ (5, 0), fun i ↦ i.elim, fun i ↦ i.elim, ?_⟩
  intro h
  have bad := h (mem_univ (0 : ℝ))
  norm_num at bad

def crossing (i : Bool) (t : ℝ) : State := if i then (3 + t, 1) else (4, 0)

theorem crossing_run (i : Bool) : IsSolutionOn F (crossing i) univ := by
  cases i
  · exact stationary 4 univ
  · intro t _
    have h : F (t, crossing true t) = (1, 0) := by
      simp [F, ControlAffineSystem.closedLoop, integrator, crossing]
    rw [h]
    exact (((hasDerivAt_id' t).const_add (3 : ℝ)).prodMk
      (hasDerivAt_const t (1 : ℝ))).hasDerivWithinAt

/-- Position agrees at time zero but velocity disagrees there. -/
theorem velocity_conflict :
    ConsistentOn (fun i t ↦ (crossing i t).1) (fun i t ↦ (y i t).1) {0} ∧
    ¬ ∃ z, IsRelativeOn crossing y z {0} := by
  refine ⟨?_, ?_⟩
  · rintro (_ | _) (_ | _) t ht
    all_goals obtain rfl := mem_singleton_iff.mp ht
    all_goals norm_num [crossing, y]
  · rw [exists_relative_prod_iff]
    rintro ⟨_, hv⟩
    have h := hv false true 0 (mem_singleton _)
    norm_num [crossing, y] at h

/-- Even perfect algebraic compatibility does not impose the kinematic ODE. -/
def fictitious (i : Bool) (t : ℝ) : State := (4 + t, 0) - y i t

theorem not_physical : ConsistentOn fictitious y univ ∧
    ¬ ∃ z, IsRelativeOn fictitious y z univ ∧ IsSolutionOn F z univ := by
  have h : IsRelativeOn fictitious y (fun t ↦ (4 + t, 0)) univ := fun _ _ _ ↦ rfl
  refine ⟨h.consistent, ?_⟩
  rintro ⟨z, hz, hF⟩
  have eq : z = fun t ↦ (4 + t, 0) := funext fun t ↦ hz.unique h (mem_univ t)
  subst z
  have hz₀ := hF 0 (mem_univ 0)
  rw [hasDerivWithinAt_univ] at hz₀
  have bad := hz₀.unique (((hasDerivAt_id' (0 : ℝ)).const_add (4 : ℝ)).prodMk
    (hasDerivAt_const 0 (0 : ℝ)))
  norm_num [F, ControlAffineSystem.closedLoop, integrator] at bad

end

end RelativeChecks
