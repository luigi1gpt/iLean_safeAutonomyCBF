module

import ILeanSafeAutonomyCBF.EventDriven.Program
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexample 158. The algebraic CLF row can miss a right derivative in (7.8)

The product carries the maximum norm. The plant and model are identical,
and the command passes the input box and the hard row. The discrepancy
occurs at the initial tie of the two absolute coordinate values.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace Counterexamples.MaxNormCLF

noncomputable section

def path (t : ℝ) : ℝ × ℝ := (1 + t, 1 - t)

def model : ControlAffineSystem (ℝ × ℝ) ℝ where
  f _ := 0
  g _ := (ContinuousLinearMap.id ℝ ℝ).prod (-(ContinuousLinearMap.id ℝ ℝ))
  inputs := (InputBox.scalar (-2) 2).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

/-- The hard row is u − 1 ≥ 0. -/
def Q : Program (ℝ × ℝ) ℝ Unit where
  model := model
  y := path 0
  target := 0
  ε := 1
  ε_pos := one_pos
  box := InputBox.scalar (-2) 2
  inputs_eq := rfl
  dir _ := 1
  R := ⟨-1, 0, 0, fun _ ↦ 1, fun _ ↦ 1⟩
  ordered _ := le_rfl
  p := 1
  p_pos := one_pos

def V (z : ℝ × ℝ) := ‖z - Q.target‖ ^ 2
def unitCommand : Unit → ℝ := fun _ ↦ 1

theorem physical : command Q.dir unitCommand = 1 := by
  simp [command, Q, unitCommand]

theorem allowed : (1 : ℝ) ∈ Q.model.inputs := InputBox.mem_scalar.mpr (by norm_num)

theorem robust : 0 ≤ Q.R.row unitCommand := by
  norm_num [Q, unitCommand, Envelope.row, Robust.robustRow, Robust.signedTerm]

theorem path_deriv (t : ℝ) : HasDerivAt path (1, -1) t :=
  ((hasDerivAt_id' t).const_add 1).prodMk ((hasDerivAt_id' t).const_sub 1)

theorem run : IsJointRunOn (field model) Q.model (fun _ ↦ command Q.dir unitCommand)
    path path (Icc 0 1) := by
  rw [physical]
  have he (z : ℝ × ℝ) : field model z 1 = (1, -1) := by simp [field, model]
  have hs (t : ℝ) : HasDerivWithinAt path (field model (path t) 1) (Icc 0 1) t :=
    (he _).symm ▸ (path_deriv t).hasDerivWithinAt
  exact ⟨fun _ _ ↦ allowed, fun t _ ↦ hs t, fun t _ ↦ hs t⟩

theorem trace (t : ℝ) : (V ∘ path) t = (1 + |t|) ^ 2 := by
  change ‖path t - (0 : ℝ × ℝ)‖ ^ 2 = _
  rw [sub_zero, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  change max |1 + t| |1 - t| ^ 2 = _
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ 1 + t),
      max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
  · rw [abs_of_nonpos h, abs_of_nonneg (by linarith : 0 ≤ 1 - t),
      max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩), sub_eq_add_neg]

theorem right {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (V ∘ path) (2 * (1 + t)) (Ici 0) t := by
  have hp : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + t)) t := by
    simpa using! ((hasDerivAt_id' t).const_add 1).pow 2
  exact hp.hasDerivWithinAt.congr_of_mem (fun s hs ↦ by rw [trace, abs_of_nonneg hs]) ht

theorem left : HasDerivWithinAt (V ∘ path) (-2) (Iic 0) 0 := by
  have hp : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2) 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).const_sub 1).pow 2
  exact hp.hasDerivWithinAt.congr_of_mem
    (fun s hs ↦ by rw [trace, abs_of_nonpos hs, sub_eq_add_neg]) self_mem_Iic

theorem right_at_start : HasDerivWithinAt (V ∘ path) 2 (Ici 0) 0 := by
  simpa using right (t := 0) le_rfl

theorem within_start : derivWithin (V ∘ path) (Icc 0 1) 0 = 2 :=
  (right_at_start.mono Icc_subset_Ici_self).derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ (left_mem_Icc.mpr zero_le_one))

theorem trace_not_diff : ¬ DifferentiableAt ℝ (V ∘ path) 0 := by
  intro hd
  have hr := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)
  have hl := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _)
  rw [right_at_start.derivWithin (uniqueDiffWithinAt_Ici _)] at hr
  rw [left.derivWithin (uniqueDiffWithinAt_Iic _)] at hl
  linarith

theorem state_not_diff : ¬ DifferentiableAt ℝ V Q.y :=
  fun hd ↦ trace_not_diff (hd.comp 0 (path_deriv 0).differentiableAt)

theorem zero_operator : fderiv ℝ V Q.y = 0 :=
  fderiv_zero_of_not_differentiableAt state_not_diff

theorem start_value : V Q.y = 1 := by
  change (V ∘ path) 0 = 1
  rw [trace]
  norm_num

theorem algebraic (u : ℝ) : Q.model.clfValue V Q.ε Q.y u = 1 := by
  rw [clfValue, lieF, lieG, zero_operator, start_value]
  simp [Q]

theorem point_iff (d : ℝ) : Q.point.Feasible (unitCommand, d) ↔ 1 ≤ d := by
  rw [Q.feasible_iff, physical]
  change 1 ∈ Q.model.inputs ∧ 0 ≤ Q.R.row unitCommand ∧ Q.model.clfValue V Q.ε Q.y 1 ≤ d ↔ _
  simp only [allowed, robust, algebraic, true_and]

theorem derivative_iff (d : ℝ) :
    derivWithin (V ∘ path) (Icc 0 1) 0 + Q.ε * V (path 0) ≤ d ↔ 3 ≤ d := by
  rw [within_start, show V (path 0) = 1 from start_value]
  norm_num [Q]

/-- The original fixed-hold interface requires no continuity of the slack. -/
def slack (t : ℝ) := Q.model.clfValue V Q.ε (path t) 1

/-- Away from the initial tie, the first component locally determines the norm. -/
theorem smooth_after {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ V (path t) := by
  have h : ‖(path t).2‖ < ‖(path t).1‖ := by
    simp only [path, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith : 0 < 1 + t)]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hd : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.1 ^ 2) (path t) :=
    differentiableAt_fst.pow 2
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.norm.eventually_lt continuousAt_fst.norm h] with z hz
  change ‖z - (0 : ℝ × ℝ)‖ ^ 2 = _
  rw [sub_zero, Prod.norm_def, max_eq_left hz.le, Real.norm_eq_abs, sq_abs]

/-- The algebraic slack is exact for every positive time, but jumps at zero. -/
theorem slack_after {t : ℝ} (ht : 0 < t) : slack t = 2 * (1 + t) + (1 + t) ^ 2 := by
  have hd := (smooth_after ht).hasFDerivAt.comp_hasDerivAt t (path_deriv t)
  have h := hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht.le)
  rw [(right ht.le).derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht.le)] at h
  have he : Q.model.f (path t) + Q.model.g (path t) 1 = (1, -1) := by simp [Q, model]
  rw [slack, clfValue, lieF, lieG, ContinuousLinearMap.comp_apply, ← map_add, he, ← h]
  change _ + 1 * (V ∘ path) t = _
  rw [one_mul, trace, abs_of_pos ht]

theorem hold : Q.FeasibleOn 1 (field model) (path 0) path path unitCommand slack := by
  refine ⟨one_pos, rfl, rfl, run, robust, ?_⟩
  intro t _
  rw [physical]
  exact le_rfl

/-- A legal command on a genuine model solution passes the algebraic event and
hold tests. Its initial slack is too small for the right derivative in (7.8). -/
theorem counterexample158 :
    (∀ t, (V ∘ path) t = (1 + |t|) ^ 2) ∧
    ¬ DifferentiableAt ℝ (V ∘ path) 0 ∧
    ¬ DifferentiableAt ℝ V Q.y ∧ fderiv ℝ V Q.y = 0 ∧
    HasDerivWithinAt (V ∘ path) 2 (Ici 0) 0 ∧
    derivWithin (V ∘ path) (Icc 0 1) 0 = 2 ∧
    (∀ d, Q.point.Feasible (unitCommand, d) ↔ 1 ≤ d) ∧
    (∀ d, derivWithin (V ∘ path) (Icc 0 1) 0 + Q.ε * V (path 0) ≤ d ↔ 3 ≤ d) ∧
    Q.point.Feasible (unitCommand, 1) ∧ slack 0 = 1 ∧
    (∀ t > 0, slack t = 2 * (1 + t) + (1 + t) ^ 2) ∧
    Q.FeasibleOn 1 (field model) (path 0) path path unitCommand slack ∧
    ¬ (∀ t ∈ Icc (0 : ℝ) 1, derivWithin (V ∘ path) (Icc 0 1) t + Q.ε * V (path t) ≤ slack t) := by
  refine ⟨trace, trace_not_diff, state_not_diff, zero_operator, right_at_start, within_start,
    point_iff, derivative_iff, (point_iff 1).mpr le_rfl, algebraic 1,
    fun _ ht ↦ slack_after ht, hold, ?_⟩
  intro h
  have hbad := (derivative_iff _).mp (h 0 (left_mem_Icc.mpr zero_le_one))
  rw [show slack 0 = 1 from algebraic 1] at hbad
  norm_num at hbad

end

end Counterexamples.MaxNormCLF
