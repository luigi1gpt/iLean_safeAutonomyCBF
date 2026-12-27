module

import ILeanSafeAutonomyCBF.EventDriven.Error
import ILeanSafeAutonomyCBF.EventDriven.Reset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! # State synchronization and the next command in Algorithm 1 -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace ModelResetTests

noncomputable section

def plant (_ u : ℝ) : ℝ := 1 + 2 * u

def old : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := Icc 0 2
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def updated := shiftDrift old 0 (-2) 1

def coord (_ : Unit) : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ

theorem sync : IsModelReset old updated 0 (-2) 0 1 :=
  shiftDrift_reset old 0 (-2) 1

theorem before :
    IsJointRunOn plant old (fun _ ↦ 0) id (fun _ ↦ -2) (Icc (-2) 0) := by
  refine ⟨fun _ _ ↦ ⟨le_rfl, by norm_num⟩, ?_, ?_⟩
  · intro t _
    change HasDerivWithinAt id (1 + 2 * (0 : ℝ)) _ t
    rw [mul_zero, add_zero]
    exact (hasDerivAt_id t).hasDerivWithinAt
  · intro t _
    change HasDerivWithinAt (fun _ ↦ (-2 : ℝ)) (0 + 0) _ t
    rw [zero_add]
    exact (hasDerivAt_const t _).hasDerivWithinAt

theorem after :
    IsJointRunOn plant updated (fun _ ↦ 2) (fun t ↦ 5 * t) (fun t ↦ 3 * t) (Icc 0 1) := by
  refine ⟨fun _ _ ↦ ⟨by norm_num, le_rfl⟩, ?_, ?_⟩
  · intro t _
    change HasDerivWithinAt (fun t ↦ 5 * t) (1 + 2 * (2 : ℝ)) _ t
    norm_num
    simpa using ((hasDerivAt_id' t).const_mul (5 : ℝ)).hasDerivWithinAt (s := Icc 0 1)
  · intro t _
    change HasDerivWithinAt (fun t ↦ 3 * t) (0 + (0 + 1 - 0) + (2 : ℝ)) _ t
    norm_num
    simpa using ((hasDerivAt_id' t).const_mul (3 : ℝ)).hasDerivWithinAt (s := Icc 0 1)

/-- The old state error starts at zero and reaches two. The drift corrects the
entire old velocity error. Even so, switching to the legal command two sends
the right derivative outside the band of radius 3/2. -/
theorem switching :
    stateError id (fun _ ↦ -2) (-2) = 0 ∧
    stateError id (fun _ ↦ -2) 0 = (2 : ℝ) ∧
    derivWithin (stateError id (fun _ ↦ -2)) (Icc (-2) 0) 0 = 1 ∧
    stateError (fun t ↦ 5 * t) (fun t ↦ 3 * t) 0 = 0 ∧
    derivWithin (stateError (fun t ↦ 5 * t) (fun t ↦ 3 * t)) (Icc 0 1) 0 = 2 ∧
    3 / 2 < |errorRate plant updated 0 0 2| := by
  rw [derivWithin_stateError before (uniqueDiffOn_Icc (by norm_num)) (by norm_num),
    derivWithin_stateError after (uniqueDiffOn_Icc zero_lt_one) (by norm_num)]
  norm_num [stateError, errorRate, plant, field, old, updated, shiftDrift]

/-- One legal replacement command passes the tighter band. The exact interval
test evaluates the correction against that command. -/
theorem smaller_switch :
    (1 : ℝ) ∈ updated.inputs ∧ ∀ i, |coord i (errorRate plant updated 0 0 1)| < 3 / 2 := by
  refine ⟨⟨zero_le_one, by norm_num⟩, ?_⟩
  apply (sync.strict_iff plant coord (fun _ ↦ 3 / 2) 0 1).mpr
  intro i
  norm_num [Set.mem_Ioo, coord, resetMismatch, field, plant, old, updated, shiftDrift]

/-- Before the solve, a band of radius three accommodates every allowed
replacement command, including both boundary commands. -/
theorem all_inputs :
    ∀ v ∈ updated.inputs, ∀ i, |coord i (errorRate plant updated 0 0 v)| < 3 := by
  apply sync.strict_for_inputs plant coord (fun _ ↦ 3) (fun _ ↦ 2) 0
  · intro v hv i
    change 0 ≤ v ∧ v ≤ 2 at hv
    change |(1 + 2 * v - (1 + 2 * 0)) - (v - 0)| ≤ 2
    rw [mul_zero, add_zero, add_sub_cancel_left, sub_zero, two_mul, add_sub_cancel_right,
      abs_of_nonneg hv.1]
    exact hv.2
  · intro i
    norm_num [coord, field, plant, old]

def samples (n : ℕ) : ℝ := if n = 1 then 1 else 0

/-- Even if the new command is unchanged and the old error rate is zero,
adding the entire sum again can reintroduce a previous sample. -/
theorem old_sample :
    samples 1 = errorRate plant old 0 (-2) 0 ∧ samples 2 = errorRate plant updated 0 0 0 ∧
    driftSum samples 1 = 1 ∧ driftSum samples 2 = 1 ∧
    errorRate plant updated 0 0 0 = 0 ∧
    errorRate plant (shiftDrift updated 0 0 (driftSum samples 2)) 0 0 0 = -1 := by
  have hd : samples 2 = plant 0 0 - field updated 0 0 := by
    norm_num [samples, plant, field, updated, shiftDrift, old]
  have h := shiftDrift_reset updated 0 0 (driftSum samples 2)
  unfold errorRate
  rw [h.residual_sum plant 0 0 hd]
  norm_num [driftSum, Finset.sum_range_succ, samples, plant, field, resetMismatch, old,
    updated, shiftDrift]

end

end ModelResetTests
