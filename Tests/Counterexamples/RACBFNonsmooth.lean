module

import all Tests.RACBFSelection
import ILeanSafeAutonomyCBF.Synthesis.RelaxationQP
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample 137: a kink in the squared tracking error

The abstract design allows an arbitrary error function. At r = 1 the
totalized Fréchet derivative of (1 + |r - 1|)² vanishes, but the actual
trajectory with ν = 1 has right derivative 2 for that same CLF. This
tests a generalization of (6.32). The smooth normal form is unaffected.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.RACBF
open Tests.RACBFSelection (A data scalar_certificate aux_row row)

namespace Counterexamples.RACBFNonsmooth

noncomputable section

abbrev State := ℝ × ℝ
abbrev Cmd := (ℝ × ℝ) × ℝ

def cusp (r : ℝ) := |r - 1|
def e (r : ℝ) := 1 + cusp r
def V (r : ℝ) := e r ^ 2

theorem left : HasDerivWithinAt V (-2) (Iic 1) 1 := by
  have h := ((hasDerivAt_id' (1 : ℝ)).const_sub 2).fun_pow 2
  norm_num at h
  refine h.hasDerivWithinAt.congr_of_mem ?_ self_mem_Iic
  intro z hz
  rw [V, e, cusp, abs_of_nonpos (sub_nonpos.mpr hz)]
  ring

theorem right : HasDerivWithinAt V 2 (Ici 1) 1 := by
  have h := (hasDerivAt_id' (1 : ℝ)).fun_pow 2
  norm_num at h
  refine h.hasDerivWithinAt.congr_of_mem ?_ self_mem_Ici
  intro z hz
  rw [V, e, cusp, abs_of_nonneg (sub_nonneg.mpr hz)]
  ring

theorem kink : ¬ DifferentiableAt ℝ V 1 := by
  intro hd
  have hl := (uniqueDiffOn_Iic _ _ self_mem_Iic).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt left
  have hr := (uniqueDiffOn_Ici _ _ self_mem_Ici).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt right
  linarith

theorem totalized : fderiv ℝ V 1 = 0 := fderiv_zero_of_not_differentiableAt kink

theorem error_kink : ¬ DifferentiableAt ℝ e 1 := fun h ↦ kink (h.pow 2)

/-- Differentiability of the error itself is stronger than needed. Removing
the offset preserves its kink and makes the squared error smooth. -/
theorem smooth_square :
    ¬ DifferentiableAt ℝ cusp 1 ∧ ContDiff ℝ 1 (fun r ↦ cusp r ^ 2) := by
  refine ⟨fun h ↦ error_kink (h.const_add 1), ?_⟩
  simp only [cusp, sq_abs]
  exact (contDiff_id.sub contDiff_const).pow 2

def bounds : PACBF.TimedBox ℝ Unit where
  coord _ := ContinuousLinearMap.id ℝ ℝ
  lower _ _ := -2
  upper _ _ := 2
  lower_lip _ := ⟨_, LipschitzWith.const _⟩
  upper_lip _ := ⟨_, LipschitzWith.const _⟩

def B : Design ℝ ℝ ℝ Unit (data 1) where
  plant := A
  aux := A
  bounds := bounds
  error := e
  rate := 1
  rate_pos := zero_lt_one
  C s := s ^ 2
  weight := 1
  weight_pos := zero_lt_one

def path (t : ℝ) : State := (2 + t, 1 + t)

/-- The two inputs stay constant. Only the free slack jumps after t = 0. -/
def cmd (t : ℝ) : Cmd := ((1, 1), if t = 0 then 1 else 8)

theorem hard (t : ℝ) (ht : 0 ≤ t) : (1, 1) ∈ (B.point t (path t)).hard := by
  have ha := aux_row 1 t (1 + t) 1
  have hp : value A A (data 1) t (path t) (1, 1) = 1 := by
    rw [row, Examples.SingleIntegrator.value]
    unfold path
    ring
  exact ⟨⟨⟨mem_univ _, mem_univ _, ha.symm ▸ (show 0 ≤ 1 + 1 * (1 + t) by linarith)⟩,
    hp.symm ▸ zero_le_one⟩, fun _ ↦ (show (1 : ℝ) ∈ Icc (-2) 2 by norm_num)⟩

theorem residual (t : ℝ) :
    (B.point t (path t)).residual (1, 1) = deriv V (1 + t) + V (1 + t) := by
  change fderiv ℝ V (1 + t) 0 + fderiv ℝ V (1 + t) 1 + 1 * V (1 + t) = _
  rw [map_zero, zero_add, one_mul, deriv]

theorem algebraic : (B.point 0 (path 0)).residual (1, 1) = 1 := by
  rw [residual, add_zero, deriv, totalized]
  norm_num [V, e, cusp]

theorem positive_time {t : ℝ} (ht : 0 < t) :
    (B.point t (path t)).residual (1, 1) = 2 * (1 + t) + (1 + t) ^ 2 := by
  have he (r : ℝ) (hr : 1 < r) : V r = r ^ 2 := by
    rw [V, e, cusp, abs_of_pos (sub_pos.mpr hr)]
    ring
  have h := (hasDerivAt_id' (1 + t)).fun_pow 2
  norm_num at h
  have hd : HasDerivAt V (2 * (1 + t)) (1 + t) := by
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show 1 < 1 + t by linarith)] with r hr
    exact he r hr
  rw [residual, hd.deriv, he _ (by linarith)]

theorem process : B.FeasibleOn (2, 1) 1 path cmd := by
  refine ⟨by norm_num [path], ?_, ?_⟩
  · intro t _
    have h : (joint A A).closedLoop (fun p ↦ (cmd p.1).1) (t, path t) = (1, 1) := by
      ext <;> simp [joint, A, Examples.SingleIntegrator.integrator, closedLoop, augment, cmd]
    erw [h]
    exact (((hasDerivAt_id' t).const_add 2).prodMk
      ((hasDerivAt_id' t).const_add 1)).hasDerivWithinAt
  · intro t ht
    refine ⟨hard t ht.1, ?_⟩
    rcases ht.1.eq_or_lt with h | h
    · subst t
      simp [cmd, algebraic]
    · simp [cmd, h.ne', positive_time h]
      nlinarith [ht.2]

/-- The running cost is constant on (0,1], so the jump is integrable. -/
theorem admissible : B.Admissible (2, 1) 1 path cmd := by
  refine ⟨process, (intervalIntegrable_const (c := (66 : ℝ))).congr ?_⟩
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  change 66 = ‖(cmd t).1.1‖ ^ 2 + 1 * (cmd t).1.2 ^ 2 + 1 * (cmd t).2 ^ 2
  norm_num [cmd, ht.1.ne']

/-- The auxiliary and physical barriers both stay strictly positive. -/
theorem strict_safe (t : ℝ) (ht : 0 ≤ t) : path t ∈ safe B.plant B.aux (data 1) t ∧
    0 < (path t).2 ∧ (path t).2 < (path t).1 := by
  have hr : 0 < (path t).2 := by unfold path; dsimp; linarith
  have hx : (path t).2 < (path t).1 := by unfold path; dsimp; linarith
  refine ⟨?_, hr, hx⟩
  constructor <;> intro i hi <;> change i < 1 at hi <;> obtain rfl : i = 0 := by omega
  · exact sub_nonneg.mpr hx.le
  · exact hr.le

theorem along : HasDerivWithinAt (fun t ↦ V (path t).2) 2 (Icc 0 1) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_add 1).fun_pow 2
  norm_num at h
  refine h.hasDerivWithinAt.congr_of_mem ?_ (left_mem_Icc.mpr zero_le_one)
  intro t ht
  simp [path, V, e, cusp, abs_of_nonneg ht.1]

/-- Every right derivative on the actual interval gives residual 3,
strictly above the slack accepted by the algebraic point problem. -/
theorem true_residual {d : ℝ} (hd : HasDerivWithinAt (fun t ↦ V (path t).2) d (Icc 0 1) 0) :
    d + B.rate * V (path 0).2 = 3 ∧ (cmd 0).2 < d + B.rate * V (path 0).2 := by
  have he := (uniqueDiffOn_Icc zero_lt_one _ (left_mem_Icc.mpr zero_le_one)).eq_deriv _ hd along
  norm_num [he, B, V, e, cusp, path, cmd]

/-- A safe, integrable process passes the algebraic test at every time but
admits no right derivative satisfying the claimed soft row at the start. -/
theorem counterexample :
    IsRACBFWith B.plant B.aux (data 1) 0 ∧ B.Admissible (2, 1) 1 path cmd ∧
    (∀ t ∈ Icc 0 1, path t ∈ safe B.plant B.aux (data 1) t) ∧
    ¬ DifferentiableAt ℝ V 1 ∧ fderiv ℝ V 1 = 0 ∧
    (B.point 0 (path 0)).residual (cmd 0).1 = 1 ∧ (cmd 0).2 = 1 ∧
    HasDerivWithinAt (fun t ↦ V (path t).2) 2 (Icc 0 1) 0 ∧
    ∀ d, HasDerivWithinAt (fun t ↦ V (path t).2) d (Icc 0 1) 0 →
      d + B.rate * V (path 0).2 = 3 ∧ (cmd 0).2 < d + B.rate * V (path 0).2 :=
  ⟨scalar_certificate zero_lt_one, admissible, fun t ht ↦ (strict_safe t ht.1).1,
    kink, totalized, algebraic, by simp [cmd], along, fun _ ↦ true_residual⟩

end

end Counterexamples.RACBFNonsmooth
