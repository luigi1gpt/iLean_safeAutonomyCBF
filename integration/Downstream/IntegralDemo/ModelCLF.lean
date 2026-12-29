module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Model-side CLF through a target crossing

A unit command drives the scalar model from 0 to 2 and the plant from
0 to 4. The model passes through its target 1 halfway through the hold.
The derivative test uses the model path, including both one-sided endpoints.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace IntegralDemo.ModelCLF

noncomputable section

def model : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar 0 2).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def Q : Program ℝ ℝ Unit where
  model := model
  y := 0
  target := 1
  ε := 3
  ε_pos := by norm_num
  box := InputBox.scalar 0 2
  inputs_eq := rfl
  dir _ := 1
  R := ⟨0, 0, 0, fun _ ↦ 1, fun _ ↦ 1⟩
  ordered _ := le_rfl
  p := 1
  p_pos := one_pos

def plant (_ u : ℝ) := 2 * u
def path (t : ℝ) := 2 * t
def v (_ : Unit) : ℝ := 1

theorem physical : command Q.dir v = 1 := by
  simp [command, Q, v]

theorem robust : 0 ≤ Q.R.row v := by
  norm_num [Q, Envelope.row, Robust.robustRow, Robust.signedTerm, v]

theorem run :
    IsJointRunOn plant Q.model (fun _ ↦ command Q.dir v) path id (Icc 0 2) := by
  rw [physical]
  refine ⟨fun _ _ ↦ InputBox.mem_scalar.mpr (by norm_num), ?_, ?_⟩
  · intro t _
    unfold path
    simpa [plant] using
      ((hasDerivAt_id' t).const_mul (2 : ℝ)).hasDerivWithinAt (s := Icc 0 2)
  · intro t _
    simpa [Q, closedLoop, model] using (hasDerivAt_id t).hasDerivWithinAt (s := Icc 0 2)

abbrev V := trackingSq Q.target

theorem slope {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    derivWithin (V ∘ id) (Icc 0 2) t = 2 * (t - 1) := by
  have hd : HasDerivAt (V ∘ id) (2 * (t - 1)) t := by
    change HasDerivAt (fun z : ℝ ↦ ‖z - 1‖ ^ 2) _ t
    simpa [Real.norm_eq_abs, sq_abs] using! ((hasDerivAt_id' t).sub_const 1).pow 2
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2) t ht)

theorem row {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    derivWithin (V ∘ id) (Icc 0 2) t + Q.ε * V (id t) = (3 * t - 1) * (t - 1) := by
  rw [slope ht]
  simp only [V, trackingSq, Q, id_eq, Real.norm_eq_abs, sq_abs]
  ring

/-- The model's signed rate changes sign at the target. -/
theorem slopes :
    derivWithin (V ∘ id) (Icc 0 2) 0 = -2 ∧
    derivWithin (V ∘ id) (Icc 0 2) 1 = 0 ∧
    derivWithin (V ∘ id) (Icc 0 2) 2 = 2 := by
  rw [slope (t := 0) (by norm_num), slope (t := 1) (by norm_num),
    slope (t := 2) (by norm_num)]
  norm_num

/-- The same command at the event passes exactly for slacks at least 1. -/
theorem event (d : ℝ) : Q.point.Feasible (v, d) ↔ 1 ≤ d := by
  rw [Q.feasible_iff_deriv_inner (by norm_num : (0 : ℝ) < 2) rfl run d,
    and_iff_right robust]
  change derivWithin (V ∘ id) (Icc 0 2) 0 + Q.ε * V (id 0) ≤ d ↔ _
  rw [row (t := 0) (by norm_num)]
  norm_num

/-- The derivative criterion is exact on the whole prescribed model path. -/
theorem hold (δ : ℝ → ℝ) : Q.FeasibleOn 2 plant 0 path id v δ ↔
    ∀ t ∈ Icc (0 : ℝ) 2, (3 * t - 1) * (t - 1) ≤ δ t := by
  rw [Q.feasibleOn_iff_deriv_inner (by norm_num : (0 : ℝ) < 2)
    (show path 0 = 0 by simp [path]) rfl run, and_iff_right robust]
  refine forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
  change derivWithin (V ∘ id) (Icc 0 2) t + Q.ε * V (id t) ≤ δ t ↔ _
  rw [row ht]

/-- The affine slack is tight at both endpoints of the hold. -/
theorem varying : Q.FeasibleOn 2 plant 0 path id v (fun t ↦ 1 + 2 * t) := by
  rw [hold]
  intro t ht
  nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

/-- A constant slack must cover the endpoint at time 2. -/
theorem constant (d : ℝ) : Q.FeasibleOn 2 plant 0 path id v (fun _ ↦ d) ↔ 5 ≤ d := by
  rw [hold]
  constructor
  · intro h
    have he := h 2 (by norm_num)
    norm_num at he
    exact he
  · intro hd t ht
    have h := (hold _).mp varying t ht
    linarith [ht.2]

/-- The Chapter 2 estimate applies to the model trajectory with the
verified affine slack. The quadratic objective uses the physical input norm. -/
theorem reuse :
    Q.model.RelaxedAlong V Q.ε (fun _ ↦ command Q.dir v) id (fun t ↦ 1 + 2 * t) (Icc 0 2) ∧
    IsQuadraticObjective Q.point.cost :=
  ⟨varying.model_relaxedAlong, Q.quadratic_cost_inner⟩

/-- Restart the value estimate on any subinterval, using the largest
slack on that subinterval instead of the full-hold bound 5. -/
theorem value_bound {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ 2) :
    (t - 1) ^ 2 ≤ Real.exp (-3 * (t - a)) * (a - 1) ^ 2 +
      (1 + 2 * t) / 3 * (1 - Real.exp (-3 * (t - a))) := by
  have h := reuse.1.value_le (D := 1 + 2 * t) hat (Icc_subset_Icc ha ht)
    (fun s hs ↦ by linarith [hs.2])
  simpa only [V, trackingSq, Q, Real.norm_eq_abs, sq_abs, id_eq] using h

/-- Exact range of constant slacks passing all three event inequalities
but failing on the prescribed hold, even with smooth squared distance. -/
theorem event_only_slacks (d : ℝ) :
    ((command Q.dir v ∈ Q.model.inputs ∧ 0 ≤ Q.R.row v ∧
      Q.model.clfValue (fun z ↦ ‖z - Q.target‖ ^ 2) Q.ε Q.y (command Q.dir v) ≤ d) ∧
      ¬ Q.FeasibleOn 2 plant 0 path id v (fun _ ↦ d)) ↔ d ∈ Ico (1 : ℝ) 5 := by
  rw [← Q.feasible_iff, event, constant, not_le, mem_Ico]

end

end IntegralDemo.ModelCLF
