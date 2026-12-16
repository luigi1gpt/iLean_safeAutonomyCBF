module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator

/-! # A nonzero input coefficient need not distinguish admissible controls -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.SingleIntegrator

namespace RestrictedInputsCounterexample

noncomputable section

/-- Keep the vector fields of the scalar integrator but allow only the zero input. -/
def restricted : ControlAffineSystem ℝ ℝ :=
  { integrator with inputs := {0}, closed_inputs := isClosed_singleton }

theorem degree_one : restricted.HasRelativeDegreeOn id univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
  intro z _ h
  have he := DFunLike.congr_fun h 1
  simp [lieG, restricted, integrator, fderiv_id] at he

/-- Even at every state, the witnesses in the ambient space cannot both be admissible. -/
theorem only_ambient_variation (z : ℝ) :
    let rate := fun u ↦ restricted.lieF id z + restricted.lieG id z u
    (∃ u v, rate u ≠ rate v) ∧
      ¬ ∃ u ∈ restricted.inputs, ∃ v ∈ restricted.inputs, rate u ≠ rate v := by
  intro rate
  refine ⟨lieG_ne_zero_iff_exists_inputs.mp (degree_one.leading z (mem_univ z)), ?_⟩
  rintro ⟨u, hu, v, hv, hne⟩
  have huv : u = v := (mem_singleton_iff.mp hu).trans (mem_singleton_iff.mp hv).symm
  exact hne (congrArg rate huv)

end

end RestrictedInputsCounterexample
