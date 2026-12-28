module

import ILeanSafeAutonomyCBF.EventDriven.ModelCLF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Model CLF on a smooth region of the maximum norm

The default product norm has corners. A held unit command keeps the model
strictly in one smooth region, including the endpoints of the hold.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven SafeAutonomyCBF.ModelMatching

namespace ModelCLFTests

noncomputable section

def model : ControlAffineSystem (ℝ × ℝ) ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.inl ℝ ℝ ℝ
  inputs := (InputBox.scalar 0 1).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def path (t : ℝ) : ℝ × ℝ := (2 + t, 1)

def Q : Program (ℝ × ℝ) ℝ Unit where
  model := model
  y := path 0
  target := 0
  ε := 1
  ε_pos := one_pos
  box := InputBox.scalar 0 1
  inputs_eq := rfl
  dir _ := 1
  R := ⟨-1, 0, 0, fun _ ↦ 1, fun _ ↦ 1⟩
  ordered _ := le_rfl
  p := 1
  p_pos := one_pos

theorem run :
    IsJointRunOn (field model) Q.model (fun _ ↦ command Q.dir (fun _ ↦ 1))
      path path (Icc 0 1) := by
  rw [show command Q.dir (fun _ ↦ 1) = 1 by simp [Q, command]]
  have hd (t : ℝ) : HasDerivAt path (1, 0) t :=
    (HasDerivAt.const_add 2 (hasDerivAt_id' t)).prodMk (hasDerivAt_const t (1 : ℝ))
  refine ⟨fun _ _ ↦ InputBox.mem_scalar.mpr ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
  · intro t _
    simpa [field, model] using (hd t).hasDerivWithinAt (s := Icc 0 1)
  · intro t _
    simpa [Q, ControlAffineSystem.closedLoop, model] using (hd t).hasDerivWithinAt (s := Icc 0 1)

theorem dominant {t : ℝ} (ht : 0 ≤ t) : ‖(path t).2‖ < ‖(path t).1‖ := by
  simp only [path, norm_one, Real.norm_eq_abs]
  exact lt_of_lt_of_le (by linarith : 1 < 2 + t) (le_abs_self _)

theorem value {t : ℝ} (ht : 0 ≤ t) : trackingSq Q.target (path t) = (2 + t) ^ 2 := by
  rw [trackingSq, show Q.target = 0 from rfl, sub_zero, Prod.norm_def,
    max_eq_left (dominant ht).le, Real.norm_eq_abs, sq_abs]
  rfl

/-- At every model state in the hold, the squared norm agrees locally
with the square of the first coordinate. -/
theorem smooth_on_path (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (trackingSq Q.target) (path t) := by
  have ho : IsOpen {z : ℝ × ℝ | ‖z.2‖ < ‖z.1‖} :=
    isOpen_lt continuous_snd.norm continuous_fst.norm
  have hd : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.1 ^ 2) (path t) :=
    differentiableAt_fst.pow 2
  apply hd.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds (dominant ht.1)] with z hz
  change ‖z.2‖ < ‖z.1‖ at hz
  rw [trackingSq, show Q.target = 0 from rfl, sub_zero, Prod.norm_def, max_eq_left hz.le,
    Real.norm_eq_abs, sq_abs]

theorem rate_on_path {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (trackingSq Q.target ∘ path) (Icc 0 1) t = 2 * (2 + t) := by
  have hd : HasDerivAt (fun s : ℝ ↦ (2 + s) ^ 2) (2 * (2 + t)) t := by
    simpa using! (HasDerivAt.const_add 2 (hasDerivAt_id' t)).pow 2
  have hd' : HasDerivWithinAt (trackingSq Q.target ∘ path) (2 * (2 + t)) (Icc 0 1) t :=
    hd.hasDerivWithinAt.congr (fun _ hs ↦ value hs.1) (value ht.1)
  exact hd'.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

def slack (t : ℝ) := 2 * (2 + t) + (2 + t) ^ 2

theorem hard : 0 ≤ Q.R.row (fun _ ↦ 1) := by
  norm_num [Q, Envelope.row, Robust.robustRow, Robust.signedTerm]

theorem decision (d : ℝ) : Q.point.Feasible (fun _ ↦ 1, d) ↔ 8 ≤ d := by
  have ht : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  rw [Q.feasible_iff_deriv_of_differentiableAt zero_lt_one rfl run (smooth_on_path 0 ht),
    and_iff_right hard, rate_on_path ht, value ht.1, show Q.ε = 1 from rfl]
  norm_num

/-- The required slack is exact at every instant, including both endpoints. -/
theorem exact_slack (δ : ℝ → ℝ) :
    Q.FeasibleOn 1 (field model) (path 0) path path (fun _ ↦ 1) δ ↔
      ∀ t ∈ Icc (0 : ℝ) 1, slack t ≤ δ t := by
  rw [Q.feasibleOn_iff_deriv_of_differentiableAt zero_lt_one rfl rfl run smooth_on_path,
    and_iff_right hard]
  refine forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
  rw [rate_on_path ht, value ht.1, show Q.ε = 1 from rfl, one_mul]
  rfl

theorem feasible :
    Q.FeasibleOn 1 (field model) (path 0) path path (fun _ ↦ 1) slack ∧
    slack 0 = 8 ∧ slack 1 = 15 :=
  ⟨(exact_slack slack).mpr fun _ _ ↦ le_rfl, by norm_num [slack], by norm_num [slack]⟩

/-- The scalar input still gives a quadratic cost despite the maximum state norm. -/
theorem costs : IsQuadraticObjective Q.point.cost ∧ IsQuadraticObjective Q.lifted.cost :=
  ⟨Q.quadratic_cost_inner, Q.lifted_quadratic_cost_inner⟩

/-- Independently, using the maximum norm in the input space can invalidate
quadraticity of effort, even allowing affine terms in the representation. -/
theorem max_effort_not_quadratic :
    ¬ IsQuadraticObjective (fun u : ℝ × ℝ ↦ ‖u‖ ^ 2) := by
  rintro ⟨A, b, c, h⟩
  let x : ℝ × ℝ := (1, 0)
  let y : ℝ × ℝ := (0, 1)
  have hx : ‖x‖ = 1 := by norm_num [x, Prod.norm_def]
  have hy : ‖y‖ = 1 := by norm_num [y, Prod.norm_def]
  have hp : ‖x + y‖ = 1 := by norm_num [x, y, Prod.norm_def]
  have hm : ‖x - y‖ = 1 := by norm_num [x, y, Prod.norm_def]
  have h₀ := h 0
  have h₁ := h x
  have h₂ := h y
  have h₃ := h (-y)
  have h₄ := h (x + y)
  have h₅ := h (x - y)
  simp only [norm_zero, norm_neg, hx, hy, hp, hm, map_zero, map_neg, map_add, map_sub,
    neg_apply, add_apply, sub_apply] at h₀ h₁ h₂ h₃ h₄ h₅
  linarith

end

end ModelCLFTests
