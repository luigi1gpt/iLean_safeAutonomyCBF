module

import ILeanSafeAutonomyCBF.EventDriven.Program
import ILeanSafeAutonomyCBF.OptimalControl.Problem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample 159. Replacing the terminal penalty reverses a strict ranking

An exact integrator is used for both dynamics. Both constant decisions pass
the whole-hold CLF check. The first is uniquely optimal among frozen event
decisions, yet the second is cheaper for the original OCP. No minimization
over time-varying slacks is assumed.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace Counterexamples.ObjectiveReversal

noncomputable section

def model : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar (-1) 1).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def P : OCP ℝ ℝ Unit where
  sys := model
  box := InputBox.scalar (-1) 1
  inputs_eq := rfl
  T := 1
  T_pos := one_pos
  initial := 0
  target := 1
  running r := r ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b z := z + 10
  smooth := contDiff_id.add contDiff_const

def Q : Program ℝ ℝ Unit where
  model := model
  y := P.initial
  target := P.target
  ε := 1
  ε_pos := one_pos
  box := P.box
  inputs_eq := rfl
  dir _ := 1
  R := ⟨0, 8, -1, fun _ ↦ 1, fun _ ↦ 1⟩
  ordered _ := le_rfl
  p := 1
  p_pos := one_pos

def path (u t : ℝ) := u * t
def coord (u : ℝ) : Unit → ℝ := fun _ ↦ u

theorem physical (v : Unit → ℝ) : command Q.dir v = v () := by
  simp [command, Q]

theorem row (v : Unit → ℝ) : Q.R.row v = 7 + v () := by
  norm_num [Envelope.row, Robust.robustRow, Robust.signedTerm, Q]

theorem run {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    IsJointRunOn (field model) Q.model (fun _ ↦ command Q.dir (coord u))
      (path u) (path u) (Icc 0 1) := by
  rw [physical]
  have hd (t : ℝ) : HasDerivWithinAt (path u) u (Icc 0 1) t := by
    simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul u).hasDerivWithinAt (s := Icc 0 1)
  refine ⟨fun _ _ ↦ InputBox.mem_scalar.mpr hu, ?_, ?_⟩
  · intro t _
    simpa [field, model, coord] using hd t
  · intro t _
    simpa [closedLoop, Q, model, coord] using hd t

theorem original {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    P.Feasible (path u) (fun _ ↦ u) ∧ P.CostIntegrable (fun _ ↦ u) := by
  have h := run hu
  rw [physical] at h
  refine ⟨⟨⟨mul_zero _, h.model, h.admissible⟩, ?_⟩, intervalIntegrable_const⟩
  intro t ht
  change 0 ≤ u * t + 10
  have ht' : t ≤ 1 := ht.2
  linarith [mul_le_mul_of_nonneg_right hu.1 ht.1]

theorem clf (z u : ℝ) :
    Q.model.clfValue (fun x ↦ ‖x - Q.target‖ ^ 2) Q.ε z u =
      (1 - z) * (1 - 2 * u - z) := by
  have hv : HasDerivAt (fun x : ℝ ↦ ‖x - Q.target‖ ^ 2) (2 * (z - 1)) z := by
    simpa [Q, P, Real.norm_eq_abs, sq_abs] using! ((hasDerivAt_id' z).sub_const 1).pow 2
  rw [clfValue, lieF, lieG, hv.hasFDerivAt.fderiv]
  simp [Q, P, model, Real.norm_eq_abs, sq_abs]
  ring

theorem frozen (v : Unit → ℝ) (d : ℝ) :
    Q.point.Feasible (v, d) ↔ v () ∈ Icc (-1 : ℝ) 1 ∧ 1 - 2 * v () ≤ d := by
  rw [Q.feasible_iff, physical, row, clf]
  change v () ∈ (InputBox.scalar (-1) 1).inputs ∧ 0 ≤ 7 + v () ∧
    (1 - 0) * (1 - 2 * v () - 0) ≤ d ↔ _
  rw [InputBox.mem_scalar, sub_zero, sub_zero, one_mul]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, by linarith [h.1.1], h.2⟩⟩

/-- On this range the relaxed row is most demanding at the event. -/
theorem hold {u d : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) (hd : 1 - 2 * u ≤ d) :
    Q.FeasibleOn 1 (field model) 0 (path u) (path u) (coord u) (fun _ ↦ d) ∧
    Q.CostIntegrable 1 (fun _ ↦ u) (fun _ ↦ d) := by
  have hbox : u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨⟨one_pos, mul_zero _, mul_zero _, run hbox, ?_, ?_⟩, intervalIntegrable_const⟩
  · rw [row]
    change 0 ≤ 7 + u
    linarith [hu.1]
  intro t ht
  rw [clf, physical]
  change (1 - u * t) * (1 - 2 * u - u * t) ≤ d
  have h₀ := mul_nonneg hu.1 ht.1
  have h₁ : u * t ≤ u := mul_le_of_le_one_right hu.1 ht.2
  have h₂ : 0 ≤ 2 - 2 * u - u * t := by linarith [hu.2]
  nlinarith [mul_nonneg h₀ h₂]

theorem point_cost (v : Unit → ℝ) (d : ℝ) :
    Q.point.cost (v, d) = v () ^ 2 + d ^ 2 := by
  change ‖command Q.dir v‖ ^ 2 + 1 * d ^ 2 = _
  rw [physical, Real.norm_eq_abs, sq_abs, one_mul]

theorem event_cost (u d : ℝ) :
    Q.integral 1 (fun _ ↦ u) (fun _ ↦ d) = u ^ 2 + d ^ 2 := by
  have h := (Q.integral_const 1 (coord u) d).2
  rw [physical, point_cost, one_mul] at h
  exact h

theorem original_cost (u : ℝ) :
    P.cost (path u) (fun _ ↦ u) = u ^ 2 + (1 - u) ^ 2 := by
  simp [OCP.cost, P, path, intervalIntegral.integral_const, Real.norm_eq_abs, sq_abs]
  ring

/-- The gap is bounded below by the squared distance to the candidate.
The remaining term is 2/5 times the surplus in the relaxed row. -/
theorem gap {v : Unit → ℝ} {d : ℝ} (hv : Q.point.Feasible (v, d)) :
    1 / 5 + (v () - 2 / 5) ^ 2 + (d - 1 / 5) ^ 2 ≤ Q.point.cost (v, d) := by
  rw [point_cost]
  linarith [((frozen v d).mp hv).2]

theorem optimum : Q.point.IsOptimal (coord (2 / 5), 1 / 5) := by
  refine ⟨(frozen _ _).mpr (by norm_num [coord]), ?_⟩
  rintro ⟨v, d⟩ hv
  rw [point_cost]
  change (2 / 5 : ℝ) ^ 2 + (1 / 5) ^ 2 ≤ _
  linarith [gap hv, sq_nonneg (v () - 2 / 5), sq_nonneg (d - 1 / 5)]

theorem unique (z : (Unit → ℝ) × ℝ) :
    Q.point.IsOptimal z ↔ z = (coord (2 / 5), 1 / 5) := by
  refine ⟨?_, fun h ↦ h.symm ▸ optimum⟩
  obtain ⟨v, d⟩ := z
  intro h
  have hle := h.2 _ optimum.1
  rw [point_cost (coord (2 / 5))] at hle
  change Q.point.cost (v, d) ≤ (2 / 5 : ℝ) ^ 2 + (1 / 5) ^ 2 at hle
  have hsum := gap h.1
  have hx : v () - 2 / 5 = 0 :=
    sq_eq_zero_iff.mp (by linarith [sq_nonneg (v () - 2 / 5), sq_nonneg (d - 1 / 5)])
  have hd : d - 1 / 5 = 0 :=
    sq_eq_zero_iff.mp (by linarith [sq_nonneg (v () - 2 / 5), sq_nonneg (d - 1 / 5)])
  exact Prod.ext (funext fun i ↦ by cases i; exact sub_eq_zero.mp hx) (sub_eq_zero.mp hd)

/-- The common-duration, frozen-domain comparison still holds. -/
theorem frozen_integral {T : ℝ} (hT : 0 < T) (v : Unit → ℝ) (d : ℝ)
    (hv : Q.point.Feasible (v, d)) :
    Q.integral T (fun _ ↦ 2 / 5) (fun _ ↦ 1 / 5) ≤
      Q.integral T (fun _ ↦ command Q.dir v) (fun _ ↦ d) := by
  have h := ((Q.optimal_iff_const_integral hT _ _).mp optimum).2 v d hv
  rw [physical (coord (2 / 5))] at h
  exact h

theorem reversal :
    Q.integral 1 (fun _ ↦ 2 / 5) (fun _ ↦ 1 / 5) = 1 / 5 ∧
    Q.integral 1 (fun _ ↦ 1 / 2) (fun _ ↦ 0) = 1 / 4 ∧
    P.cost (path (2 / 5)) (fun _ ↦ 2 / 5) = 13 / 25 ∧
    P.cost (path (1 / 2)) (fun _ ↦ 1 / 2) = 1 / 2 ∧
    Q.integral 1 (fun _ ↦ 2 / 5) (fun _ ↦ 1 / 5) <
      Q.integral 1 (fun _ ↦ 1 / 2) (fun _ ↦ 0) ∧
    P.cost (path (1 / 2)) (fun _ ↦ 1 / 2) < P.cost (path (2 / 5)) (fun _ ↦ 2 / 5) := by
  norm_num [event_cost, original_cost]

theorem not_optimal : ¬ P.IsOptimal (path (2 / 5)) (fun _ ↦ 2 / 5) := by
  intro h
  obtain ⟨hf, hi⟩ := original (u := 1 / 2) (by norm_num)
  exact (reversal.2.2.2.2.2).not_ge (h.2.2 _ _ hf hi)

/-- Counterexample 159. All competing solutions below use the same dynamics,
horizon, target, input bounds, and integrable costs. -/
theorem counterexample159 :
    P.Feasible (path (2 / 5)) (fun _ ↦ 2 / 5) ∧ P.CostIntegrable (fun _ ↦ 2 / 5) ∧
    P.Feasible (path (1 / 2)) (fun _ ↦ 1 / 2) ∧ P.CostIntegrable (fun _ ↦ 1 / 2) ∧
    Q.FeasibleOn 1 (field model) 0 (path (2 / 5)) (path (2 / 5))
      (coord (2 / 5)) (fun _ ↦ 1 / 5) ∧
    Q.CostIntegrable 1 (fun _ ↦ 2 / 5) (fun _ ↦ 1 / 5) ∧
    Q.FeasibleOn 1 (field model) 0 (path (1 / 2)) (path (1 / 2))
      (coord (1 / 2)) (fun _ ↦ 0) ∧
    Q.CostIntegrable 1 (fun _ ↦ 1 / 2) (fun _ ↦ 0) ∧
    (∀ z, Q.point.IsOptimal z ↔ z = (coord (2 / 5), 1 / 5)) ∧
    ¬ P.IsOptimal (path (2 / 5)) (fun _ ↦ 2 / 5) ∧
    Q.integral 1 (fun _ ↦ 2 / 5) (fun _ ↦ 1 / 5) = 1 / 5 ∧
    Q.integral 1 (fun _ ↦ 1 / 2) (fun _ ↦ 0) = 1 / 4 ∧
    P.cost (path (2 / 5)) (fun _ ↦ 2 / 5) = 13 / 25 ∧
    P.cost (path (1 / 2)) (fun _ ↦ 1 / 2) = 1 / 2 ∧
    Q.integral 1 (fun _ ↦ 2 / 5) (fun _ ↦ 1 / 5) <
      Q.integral 1 (fun _ ↦ 1 / 2) (fun _ ↦ 0) ∧
    P.cost (path (1 / 2)) (fun _ ↦ 1 / 2) < P.cost (path (2 / 5)) (fun _ ↦ 2 / 5) := by
  obtain ⟨oa, ia⟩ := original (u := 2 / 5) (by norm_num)
  obtain ⟨ob, ib⟩ := original (u := 1 / 2) (by norm_num)
  obtain ⟨ha, ja⟩ := hold (u := 2 / 5) (d := 1 / 5) (by norm_num) (by norm_num)
  obtain ⟨hb, jb⟩ := hold (u := 1 / 2) (d := 0) (by norm_num) (by norm_num)
  exact ⟨oa, ia, ob, ib, ha, ja, hb, jb, unique, not_optimal, reversal⟩

end

end Counterexamples.ObjectiveReversal
