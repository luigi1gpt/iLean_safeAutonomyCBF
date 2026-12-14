module

import Examples.SingleIntegrator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A pointwise relaxed inequality with no admissible hard CLF input -/

open Set SafeAutonomyCBF Examples.SingleIntegrator

namespace BoundedCLFCounterexample

noncomputable section

def boxed : ControlAffineSystem ℝ ℝ where
  f := integrator.f
  g := integrator.g
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := integrator.drift_lip
  gain_lip := integrator.gain_lip

/-- At x = 2 every admissible input has residual at least 4. The safe input -1
attains that value, so admitting a residual of 4 does not imply hard decrease. -/
theorem soft_does_not_require_hard :
    (∀ u ∈ boxed.inputs, 4 ≤ boxed.clfValue quadratic 2 2 u) ∧
    ((-1 : ℝ) ∈ boxed.safeInputs id id 2 ∧ boxed.clfValue quadratic 2 2 (-1) = 4) ∧
    boxed.clfInputs quadratic 2 2 = ∅ ∧
    ¬ boxed.IsCLFWith quadratic 1 1 2 := by
  have hmin (u : ℝ) (hu : u ∈ boxed.inputs) : 4 ≤ boxed.clfValue quadratic 2 2 u := by
    change 4 ≤ integrator.clfValue quadratic 2 2 u
    rw [quadratic_value]
    have lo : -1 ≤ u := hu.1
    linarith
  refine ⟨hmin, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · change (-1 : ℝ) ∈ Icc (-1 : ℝ) 1
    norm_num
  · change 0 ≤ integrator.cbfValue id id 2 (-1)
    norm_num [value]
  · change integrator.clfValue quadratic 2 2 (-1) = 4
    norm_num [quadratic_value]
  · apply Set.eq_empty_of_forall_notMem
    intro u hu
    exact (by norm_num : ¬ (4 : ℝ) ≤ 0) ((hmin u hu.1).trans hu.2)
  · intro h
    have hle : ((4 : ℝ) : EReal) ≤ 0 :=
      le_trans (le_iInf (fun u : boxed.inputs ↦ EReal.coe_le_coe_iff.mpr (hmin u.val u.property)))
        (h.inf_nonpos 2)
    exact (EReal.coe_pos.mpr (by norm_num : (0 : ℝ) < 4)).not_ge hle

end

end BoundedCLFCounterexample
