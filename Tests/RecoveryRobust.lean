module

import ILeanSafeAutonomyCBF.Recovery.Robust
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exact margins, conservative rejection and boundary execution in §8.2.3.1 -/

open Set SafeAutonomyCBF SafeAutonomyCBF.Recovery

namespace RecoveryRobust

noncomputable section

def plant : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem lie (x u : ℝ) : plant.lieF id x + plant.lieG id x u = u := by
  rw [← nominal_eq]
  simp [plant, nominal]

theorem norm_budget (x u c : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    RobustLower plant id x u {z | ‖z‖ ≤ W} c ↔ c + W ≤ u := by
  rw [robustLower_ball_iff _ _ _ _ _ hW, nominal_eq, lie]
  simp [ContinuousLinearMap.norm_id]

theorem zero_radius (x u : ℝ) :
    RobustLower plant id x u {z | ‖z‖ ≤ 0} (-x) ↔ 0 ≤ u + x := by
  rw [norm_budget _ _ _ le_rfl, add_zero, neg_le_iff_add_nonneg', add_comm]

theorem ball_row :
    RobustLower plant id 0 1 {z | ‖z‖ ≤ 1} (-id (id 0)) := by
  rw [← norm_cbf_iff plant id id 0 1 zero_le_one, lie]
  simp [ContinuousLinearMap.norm_id]

theorem box_row :
    RobustLower plant id 0 1 (componentBox (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 1)) (-id (id 0)) := by
  rw [← component_cbf_iff plant id id 0 1 (fun _ : Unit ↦ 1)
    (W := fun _ ↦ 1) (fun _ ↦ zero_le_one), lie]
  simp [componentMargin]

/-- Failure of a robust test is compatible with an actual favorable realization. -/
theorem conservative :
    0 < actual plant id 0 0 1 ∧
    ¬ RobustLower plant id 0 0 {z | ‖z‖ ≤ 1} 0 ∧
    ¬ RobustLower plant id 0 0 (componentBox (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 1)) 0 := by
  rw [norm_budget _ _ _ zero_le_one, robustLower_box_iff _ _ _ _ _ _ (fun _ ↦ zero_le_one)]
  norm_num [componentMargin, actual, nominal, plant]

/-- A zero second width keeps the second component equal to zero. -/
theorem coordinates (z : Bool → ℝ) :
    z ∈ componentBox (fun i ↦ Pi.single i (1 : ℝ)) (fun i ↦ if i then 0 else 2) ↔
    |z false| ≤ 2 ∧ z true = 0 := by
  rw [mem_componentBox_iff]
  simp [Bool.forall_bool]

/-- Opposite signs in two channels reinforce at the minimizing corner. -/
theorem sharp :
    IsLeast ((ContinuousLinearMap.id ℝ ℝ) ''
      componentBox (fun i : Bool ↦ if i then (1 : ℝ) else -2)
        (fun i ↦ if i then 2 else 3)) (-8) := by
  have h := component_min (ContinuousLinearMap.id ℝ ℝ)
    (fun i : Bool ↦ if i then (1 : ℝ) else -2)
    (W := fun i ↦ if i then 2 else 3) (by intro i; split <;> norm_num)
  norm_num [componentMargin, Fintype.sum_bool] at h
  simpa using h

def k (_ : ℝ × ℝ) : ℝ := 1

theorem solution :
    IsSolutionOn (fun q ↦ plant.closedLoop k q + (fun _ : ℝ ↦ (-1 : ℝ)) q.1)
      (fun _ ↦ 0) (Icc 0 1) := by
  intro t _
  simpa [plant, ControlAffineSystem.closedLoop, k] using
    (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Icc 0 1)

theorem executed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun _ ↦ (0 : ℝ)) 0 (Icc 0 1) t := by
  have h := actual_deriv (S := plant) (k := k) (w := fun _ ↦ -1) (b := id)
    solution (fun _ _ ↦ differentiableAt_id) t ht
  simpa [actual, nominal, plant, k, Function.comp_def] using h

theorem safe_ball : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (fun _ : ℝ ↦ (0 : ℝ)) t :=
  safe_on (S := plant) (k := k) (w := fun _ ↦ -1) (b := id) (α := id)
    (D := fun _ ↦ {z : ℝ | ‖z‖ ≤ 1}) solution
    (fun _ _ ↦ differentiableAt_id) le_rfl (fun _ h ↦ h.le)
    (fun _ _ ↦ by simp) (fun _ _ ↦ ball_row)

theorem safe_box : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (fun _ : ℝ ↦ (0 : ℝ)) t := by
  refine safe_on (S := plant) (k := k) (w := fun _ ↦ -1) (b := id) (α := id)
    (D := fun _ ↦
    componentBox (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 1)) solution
    (fun _ _ ↦ differentiableAt_id) le_rfl (fun _ h ↦ h.le) ?_ (fun _ _ ↦ box_row)
  intro _ _
  exact ⟨fun _ ↦ -1, fun _ ↦ by norm_num, by simp⟩

end

end RecoveryRobust
