module

public import Examples.ACCFeasibility

/-! # Joint ACC constraints with a lower bound on acceleration

The speed row raises the lower endpoint. The distance rows lower the upper
endpoint. All results are pointwise and allow equality or a reversed box.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Examples.ACC

@[expose] public noncomputable section

/-- The inequality `v' + κv ≥ 0` for the ego vehicle with `v' = u`. -/
def SpeedRow (κ : ℝ) (x : ℝ × ℝ) (u : ℝ) : Prop := -κ * x.1 ≤ u

variable (vp lo hi δ p q κ t : ℝ) (x : ℝ × ℝ)

theorem speed_inputs_Icc :
    {u ∈ Icc lo hi | SpeedRow κ x u} = Icc (max lo (-κ * x.1)) hi := by
  ext u
  simp only [mem_ofPred_eq, mem_Icc, SpeedRow, max_le_iff, and_right_comm]

/-- The Chapter 2 joint feasibility test for any family of distance caps.
The tightened lower endpoint itself is a common input when the test passes. -/
theorem speed_joint_iff {ι : Type*} (caps : ι → ℝ) :
    IsJointlyFeasible {u ∈ Icc lo hi | SpeedRow κ x u} (fun i ↦ Iic (caps i)) ↔
      max lo (-κ * x.1) ≤ hi ∧ ∀ i, max lo (-κ * x.1) ≤ caps i := by
  rw [speed_inputs_Icc, isJointlyFeasible_Icc_upper_iff]

theorem linear_speed_inputs :
    {u ∈ (sys vp lo hi).hocbfInputs (output δ) (linear p) 2 (t, x) | SpeedRow κ x u} =
      Icc (max lo (-κ * x.1)) (min hi (linearBound vp δ p x)) := by
  rw [linear_inputs, speed_inputs_Icc]

theorem linear_speed_feasible_iff :
    {u ∈ (sys vp lo hi).hocbfInputs (output δ) (linear p) 2 (t, x) | SpeedRow κ x u}.Nonempty ↔
      max lo (-κ * x.1) ≤ min hi (linearBound vp δ p x) := by
  rw [linear_speed_inputs, nonempty_Icc]

theorem quadratic_speed_inputs :
    {u ∈ (sys vp lo hi).hocbfInputs (output δ) (quadratic p) 2 (t, x) | SpeedRow κ x u} =
      Icc (max lo (-κ * x.1)) (min hi (quadraticBound vp δ p x)) := by
  rw [quadratic_inputs, speed_inputs_Icc]

theorem quadratic_speed_feasible_iff :
    {u ∈ (sys vp lo hi).hocbfInputs (output δ) (quadratic p) 2 (t, x) | SpeedRow κ x u}.Nonempty ↔
      max lo (-κ * x.1) ≤ min hi (quadraticBound vp δ p x) := by
  rw [quadratic_speed_inputs, nonempty_Icc]

/-- Optional simultaneous enforcement of both distance rows with distinct gains. -/
theorem both_speed_inputs :
    {u ∈ (sys vp lo hi).hocbfInputs (output δ) (linear p) 2 (t, x) ∩
         (sys vp lo hi).hocbfInputs (output δ) (quadratic q) 2 (t, x) | SpeedRow κ x u} =
      Icc (max lo (-κ * x.1)) (min hi (min (linearBound vp δ p x) (quadraticBound vp δ q x))) := by
  rw [linear_inputs, quadratic_inputs, Icc_inter_Icc, sup_idem, speed_inputs_Icc]
  exact congrArg (Icc _) (inf_inf_distrib_left _ _ _).symm

theorem both_speed_feasible_iff :
    {u ∈ (sys vp lo hi).hocbfInputs (output δ) (linear p) 2 (t, x) ∩
         (sys vp lo hi).hocbfInputs (output δ) (quadratic q) 2 (t, x) | SpeedRow κ x u}.Nonempty ↔
      max lo (-κ * x.1) ≤ min hi (min (linearBound vp δ p x) (quadraticBound vp δ q x)) := by
  rw [both_speed_inputs, nonempty_Icc]

end

end Examples.ACC
