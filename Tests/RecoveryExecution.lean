module

import ILeanSafeAutonomyCBF.Synthesis.RecoveryExecution
import ILeanSafeAutonomyCBF.Synthesis.RecoveryOptimum
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exact loss of one unit of commanded growth and a safe handoff

x' = u - 1. The chosen recovery rate 2 leaves actual growth 1. Stop
the recovery at the first zero or continue until the state is positive.
At the first zero an ordinary robust CBF allows a different command.
-/

open SafeAutonomyCBF SafeAutonomyCBF.FreeOCP SafeAutonomyCBF.Recovery Set MeasureTheory

namespace RecoveryExecution

noncomputable section

def plant : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar (-2) 2).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def P : FreeOCP ℝ ℝ Unit Unit Unit where
  sys := plant
  box := InputBox.scalar (-2) 2
  inputs_eq := rfl
  states := InputBox.scalar (-4) 4
  X := univ
  t₀ := 0
  initial := -1
  target := 0
  b _ := id
  smooth _ := contDiff_id
  C _ u _ := (u - 2) ^ 2
  nonneg _ _ _ := sq_nonneg _

def j : HardRow Unit Unit := .inl ()
def path (d : ℝ) : Plan ℝ ℝ := ⟨d, fun t ↦ t - 1, fun _ ↦ 2⟩

def track {d : ℝ} (hd : 0 < d) : P.Tracking where
  plan := ⟨d, fun t ↦ 2 * t, fun _ ↦ 2⟩
  time := hd
  w _ := -1
  high _ := P.hardInputs HardSpec.unitLinear 1

def spec : OCBFSpec ℝ Unit Unit where
  rows := HardSpec.unitLinear
  output := ContinuousLinearMap.id ℝ ℝ
  target q := q.1 - 1
  rate := 1
  rate_pos := one_pos
  weight := 1
  nonneg := zero_le_one
  hardBudget _ := 1
  softBudget _ := 1

theorem retained (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (i : HardRow Unit Unit) (hi : i ≠ j) :
    (2 : ℝ) ∈ (Tracking.hardRow P spec t (t - 1) i).inputs := by
  rw [Tracking.hardRow_iff]
  change ‖P.hardGradient HardSpec.unitLinear i t (t - 1)‖ * 1 ≤
    P.hardValue HardSpec.unitLinear i t (t - 1) 2
  rw [hardGradient_unitLinear, hardValue_unitLinear]
  have h := hasFDerivAt_id (𝕜 := ℝ) (t - 1)
  rcases i with ⟨⟩ | _ | _
  · exact (hi rfl).elim
  · change ‖fderiv ℝ (fun y : ℝ ↦ 4 - y) (t - 1)‖ * 1 ≤
      fderiv ℝ (fun y : ℝ ↦ 4 - y) (t - 1) (0 + 2) + (4 - (t - 1))
    erw [(h.const_sub 4).fderiv]
    simp [ContinuousLinearMap.norm_id]
    linarith [ht.2]
  · change ‖fderiv ℝ (fun y : ℝ ↦ y - -4) (t - 1)‖ * 1 ≤
      fderiv ℝ (fun y : ℝ ↦ y - -4) (t - 1) (0 + 2) + (t - 1 - -4)
    erw [(h.sub_const (-4)).fderiv]
    simp [ContinuousLinearMap.norm_id]
    linarith [ht.1]

theorem valid {d : ℝ} (hd : 0 < d) (hle : d ≤ 2) :
    (track hd).ValidRecovery spec j 1 (path d) 0 (fun _ ↦ 2) := by
  refine ⟨⟨rfl, by norm_num [path, P], ?_⟩, fun _ _ ↦ mem_univ _, ?_, ?_,
    intervalIntegrable_const (c := (0 : ℝ)^2), intervalIntegrable_const, ?_⟩
  · intro t _
    simpa [path, P, plant, track, Tracking.field, ControlAffineSystem.closedLoop,
      show (2 : ℝ) + -1 = 1 by norm_num] using!
      ((hasDerivAt_id' t).sub_const 1).hasDerivWithinAt (s := Icc (0 : ℝ) d)
  · intro t ht
    rw [Tracking.recovery_feasible_iff]
    refine ⟨⟨InputBox.mem_scalar.mpr (by norm_num [path]), retained t ⟨ht.1, ht.2.trans hle⟩⟩,
      ?_, by norm_num, ?_⟩
    · rw [Tracking.ocbf_residual]
      simp [spec, path, MovingTarget.error]
    · change 2 ≤ fderiv ℝ id (t - 1) (0 + 2)
      simp
  · simp only [Tracking.CostIntegrable, Tracking.error, Tracking.reference, track, path, sub_self]
    exact intervalIntegrable_const
  · change IntervalIntegrable (fun t ↦ fderiv ℝ id (t - 1) (0 + 2)) volume 0 d
    simp

theorem derivative (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ s - 1) 1 (Icc 0 1) t ∧
    (2 : ℝ) + -1 ≤ actual plant id (t - 1) 2 (-1) := by
  have h := valid one_pos (by norm_num)
  constructor
  · have he := h.evolves t ht
    change HasDerivWithinAt (fun s ↦ s - 1) (actual plant id (t - 1) 2 (-1)) (Icc 0 1) t at he
    simpa [actual, nominal, plant, show (2 : ℝ) + -1 = 1 by norm_num] using he
  · have hp := h.projected_lower t ht
    change 2 + fderiv ℝ id (t - 1) (-1) ≤ actual plant id (t - 1) 2 (-1) at hp
    simpa using hp

theorem net (t : ℝ) : 1 ≤ 2 + fderiv ℝ (P.hardBarrier j) ((path 1).x t) ((track one_pos).w t) := by
  change 1 ≤ 2 + fderiv ℝ id (t - 1) (-1)
  norm_num

theorem first_hit :
    ∃ s ∈ Icc (0 : ℝ) 1, s - 1 = 0 ∧ ∀ t ∈ Ico 0 s, t - 1 < 0 := by
  have h := (valid one_pos (by norm_num)).hit_of_net_rate one_pos
    (by change (0 : ℝ) - 1 < 0; norm_num) (fun t _ _ ↦ net t)
    (by change (0 : ℝ) + -(0 - 1) / 1 ≤ 1; norm_num)
  change ∃ s ∈ Icc (0 : ℝ) (0 + -(0 - 1) / 1), s - 1 = 0 ∧ ∀ t ∈ Ico 0 s, t - 1 < 0 at h
  simpa using h

theorem integral_hit :
    ∃ s ∈ Icc (0 : ℝ) 1, s - 1 = 0 ∧ ∀ t ∈ Ico 0 s, t - 1 < 0 := by
  apply (valid one_pos (by norm_num)).hit_of_integral (r := fun _ ↦ 1)
    (by change (0 : ℝ) - 1 < 0; norm_num) _ intervalIntegrable_const
    (fun t _ _ ↦ net t) (right_mem_Icc.mpr zero_le_one)
  · change -((0 : ℝ) - 1) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ)
    simp
  · change IntervalIntegrable (fun t ↦ fderiv ℝ id (t - 1) (-1)) volume 0 1
    simp

theorem strict_later :
    ∃ s ∈ Icc (0 : ℝ) 1, s - 1 = 0 ∧ (∀ t ∈ Ico 0 s, t - 1 < 0) ∧
      ∀ t ∈ Ioc s 2, 0 < t - 1 := by
  have h := (valid (by norm_num : (0 : ℝ) < 2) le_rfl).crossing_of_ball
    (W := fun _ ↦ 1) one_pos (by change (0 : ℝ) - 1 < 0; norm_num)
    (fun _ _ ↦ by change ‖(-1 : ℝ)‖ ≤ 1; simp)
    (fun t _ ↦ by change 1 + ‖fderiv ℝ id (t - 1)‖ * 1 ≤ 2; norm_num [ContinuousLinearMap.norm_id])
    (by change (0 : ℝ) + -(0 - 1) / 1 ≤ 2; norm_num)
  change ∃ s ∈ Icc (0 : ℝ) (0 + -(0 - 1) / 1), s - 1 = 0 ∧ (∀ t ∈ Ico 0 s, t - 1 < 0) ∧
    ∀ t ∈ Ioc s 2, 0 < t - 1 at h
  simpa using h

theorem switched :
    ∀ t ∈ Icc (1 : ℝ) 3, 0 ≤ P.hardBarrier j (0 : ℝ) := by
  refine (valid one_pos (by norm_num)).safe_after
    (z := fun _ ↦ 0) (k := fun _ ↦ 1) (v := fun _ ↦ -1) (α := id)
    (W := fun _ ↦ {w : ℝ | ‖w‖ ≤ 1}) (T := 3) one_pos
    (by change (0 : ℝ) - 1 < 0; norm_num) (fun t _ ↦ net t)
    (by change (0 : ℝ) + -(0 - 1) / 1 ≤ 1; norm_num) ?_
    (by change (0 : ℝ) = 1 - 1; norm_num) (fun _ h ↦ h.le)
    (fun _ _ ↦ by change ‖(-1 : ℝ)‖ ≤ 1; simp) ?_
  · intro t _
    change HasDerivWithinAt (fun _ ↦ (0 : ℝ)) (0 + 1 + -1) (Icc (1 : ℝ) 3) t
    simpa using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Icc 1 3)
  · intro t _
    apply (robustLower_ball_iff _ _ _ _ _ zero_le_one).mpr
    change -(0 : ℝ) + ‖fderiv ℝ id (0 : ℝ)‖ * 1 ≤ fderiv ℝ id 0 (0 + 1)
    simp [ContinuousLinearMap.norm_id]

end

end RecoveryExecution
