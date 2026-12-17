module

import all Tests.HOCBFDoubleIntegrator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # What the linear recursion in Remark 3.3 determines

For the double integrator, the last row depends on the sum and product
of the two slopes. The first level remembers which slope came first.
-/

open SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.DoubleIntegrator HOCBFDoubleIntegrator

namespace LinearGainOrder

theorem swap_value (k₁ k₂ : ℝ) (p : Point) (u : ℝ) :
    integrator.hocbfValue b (gain k₁ k₂) 2 p u =
      integrator.hocbfValue b (gain k₂ k₁) 2 p u := by
  rw [value, value]
  ring

theorem swap_inputs (k₁ k₂ : ℝ) (p : Point) :
    integrator.hocbfInputs b (gain k₁ k₂) 2 p =
      integrator.hocbfInputs b (gain k₂ k₁) 2 p := by
  ext u
  rw [mem_hocbfInputs_iff, mem_hocbfInputs_iff, swap_value k₁ k₂]

/-- At the same state, both input sets agree and contain the same control.
The two first levels are -1/2 and 1/2, respectively. -/
theorem same_inputs_distinct_initial_data (t : ℝ) :
    let z : ℝ × ℝ := (1, -3 / 2)
    integrator.hocbfInputs b (gain 1 2) 2 (t, z) =
      integrator.hocbfInputs b (gain 2 1) 2 (t, z) ∧
    (5 / 2 : ℝ) ∈ integrator.hocbfInputs b (gain 1 2) 2 (t, z) ∧
    z ∉ integrator.hocbfRegion b (gain 1 2) 2 t ∧
    z ∈ integrator.hocbfRegion b (gain 2 1) 2 t := by
  refine ⟨swap_inputs _ _ _, ⟨Set.mem_univ _, ?_⟩, ?_, ?_⟩
  · rw [value]
    norm_num
  · rw [region]
    norm_num
  · rw [region]
    norm_num

end LinearGainOrder
