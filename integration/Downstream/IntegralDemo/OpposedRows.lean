module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Two opposed CBF rows for a planar integrator with drift

The velocity is (w, 4+a) with |w| ≤ 1 and |a| ≤ 3. At (0,h) the two
walls have the same clearance 2-2h. This file checks feasibility at the
given state. It does not assume the safe region is forward invariant.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.OpposedRows

namespace IntegralDemo.OpposedRows

noncomputable section

abbrev Plane := ℝ × ℝ

def S : ControlAffineSystem Plane Plane where
  f _ := (0, 4)
  g _ := ContinuousLinearMap.id ℝ Plane
  inputs := box 1 3
  closed_inputs := isClosed_Icc.prod isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

/-- The same additive change s is made to both physical outputs. -/
def b (s : ℝ) (j : Bool) (x : Plane) : ℝ :=
  2 + s - 2 * x.2 + (if j then 3 / 2 else -(3 / 2)) * x.1

def residual (h s : ℝ) (j : Bool) (u : Plane) : ℝ :=
  S.cbfValue (b s j) id (0, h) u

/-- Compute both derivatives from the actual vector field and output. -/
theorem residual_eq (h s : ℝ) (j : Bool) :
    residual h s j = value (-2 * h + s) (-2) (3 / 2) 3 j := by
  funext u
  have dx := hasFDerivAt_fst (𝕜 := ℝ) (p := ((0, h) : Plane))
  have dy := hasFDerivAt_snd (𝕜 := ℝ) (p := ((0, h) : Plane))
  have hd := (((dy.const_mul 2).const_sub (2 + s)).add
    (dx.const_mul (if j then (3 : ℝ) / 2 else -(3 / 2)))).fderiv
  rw [residual, cbfValue, lieF, lieG]
  erw [hd]
  cases j <;> simp [S, b, value] <;> ring

def hard (h s : ℝ) (j : Bool) := S.cbfRow (b s j) id (0, h)

theorem family_eq (h s : ℝ) :
    (fun j ↦ (hard h s j).inputs) = rows (-2 * h + s) (-2) (3 / 2) 3 := by
  funext j
  ext u
  rw [hard, mem_cbfRow_iff]
  change 0 ≤ residual h s j u ↔ _
  rw [residual_eq]
  rfl

theorem individual_max (h : ℝ) (j : Bool) :
    IsGreatest (residual h 0 j '' S.inputs) (3 / 2 - 2 * h) := by
  rw [residual_eq, show 3 / 2 - 2 * h = -2 * h + 0 + 3 / 2 * 1 by ring]
  exact single_max (W := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) j

theorem common_max (h : ℝ) :
    IsGreatest ((fun u ↦ min (residual h 0 false u) (residual h 0 true u)) '' S.inputs)
      (-2 * h) := by
  rw [residual_eq, residual_eq, add_zero]
  exact joint_max (W := 1) (by norm_num) (by norm_num) (by norm_num)

theorem best_common (h : ℝ) {u : Plane} (hu : u ∈ S.inputs) :
    min (residual h 0 false u) (residual h 0 true u) = -2 * h ↔ u = (0, -3) := by
  rw [residual_eq, residual_eq, add_zero]
  exact joint_attains_iff (W := 1) (by norm_num) (by norm_num) hu

theorem separate (h : ℝ) :
    IsIndividuallyFeasible S.inputs (fun j ↦ (hard h 0 j).inputs) ↔ h ≤ 3 / 4 := by
  rw [family_eq]
  change IsIndividuallyFeasible (box 1 3) _ ↔ _
  rw [individual_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  constructor <;> intro <;> linarith

theorem common (h : ℝ) :
    IsJointlyFeasible S.inputs (fun j ↦ (hard h 0 j).inputs) ↔ h ≤ 0 := by
  rw [family_eq]
  change IsJointlyFeasible (box 1 3) _ ↔ _
  rw [joint_iff (by norm_num) (by norm_num) (by norm_num)]
  constructor <;> intro <;> linarith

/-- Every point in this conflict interval lies strictly inside both walls. -/
theorem conflict_interval (h : ℝ) :
    (IsIndividuallyFeasible S.inputs (fun j ↦ (hard h 0 j).inputs) ∧
      ¬ IsJointlyFeasible S.inputs (fun j ↦ (hard h 0 j).inputs)) ↔
    h ∈ Ioc (0 : ℝ) (3 / 4) ∧ ∀ j, 0 < b 0 j (0, h) := by
  rw [separate, common, not_le, mem_Ioc]
  refine ⟨fun h₁ ↦ ⟨⟨h₁.2, h₁.1⟩, fun j ↦ ?_⟩, fun h₂ ↦ ⟨h₂.1.2, h₂.1.1⟩⟩
  simp only [b, add_zero, mul_zero]
  linarith [h₁.1]

/-- Only the request a ≥ 0 can be relaxed. The slack is penalized quadratically. -/
def program (h s : ℝ) : PointProblem Plane :=
  BarrierQP.problem S.inputs (hard h s) ⟨-ContinuousLinearMap.snd ℝ ℝ ℝ, 0⟩
    (fun u ↦ u.1 ^ 2 + u.2 ^ 2) 1 zero_le_one

theorem quadratic (h s : ℝ) :
    (program h s).IsQuadraticProgram ((Bool × Bool) ⊕ Option Bool) := by
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  let g := ContinuousLinearMap.snd ℝ ℝ ℝ
  let B : InputBox Plane Bool := ⟨fun j ↦ if j then g else f,
    fun j ↦ if j then -3 else -1, fun j ↦ if j then 3 else 1⟩
  refine BarrierQP.isQP_box B ?_ ?_
  · ext u
    exact ⟨fun hu j ↦ by cases j; exact hu.1; exact hu.2, fun hu ↦ ⟨hu false, hu true⟩⟩
  · refine ⟨f.smulRight f + g.smulRight g, 0, 0, fun u ↦ ?_⟩
    simp [f, g, sq]

theorem shifted (h s : ℝ) : (program h s).IsFeasible ↔ 2 * h ≤ s := by
  rw [program, BarrierQP.isFeasible_iff, family_eq]
  change IsJointlyFeasible (box 1 3) _ ↔ _
  rw [joint_shift_iff (by norm_num) (by norm_num) (by norm_num)]
  simp

/-- Alternatively change the actuator limits while leaving both walls fixed. -/
theorem stronger_actuator {B : ℝ} (hB : 0 ≤ B) :
    IsJointlyFeasible (box 1 B) (fun j ↦ (hard (1 / 2) 0 j).inputs) ↔ 7 / 2 ≤ B := by
  rw [family_eq, brake_bound_iff zero_le_one hB (by norm_num)]
  constructor <;> intro <;> linarith

/-- Strict clearance and a strictly positive maximum for each row coexist
with infeasibility of the QP, regardless of the soft slack. -/
theorem conflict :
    (∀ j, 0 < b 0 j (0, 1 / 2)) ∧
    (∀ j, IsGreatest (residual (1 / 2) 0 j '' S.inputs) (1 / 2)) ∧
    IsIndividuallyFeasible S.inputs (fun j ↦ (hard (1 / 2) 0 j).inputs) ∧
    ¬ (program (1 / 2) 0).IsFeasible ∧
    (∀ s, (program (1 / 2) s).IsFeasible ↔ 1 ≤ s) := by
  refine ⟨fun _ ↦ by norm_num [b], fun j ↦ ?_, (separate _).mpr (by norm_num),
    ?_, fun s ↦ ?_⟩
  · have h := individual_max (1 / 2) j
    norm_num at h
    exact h
  · norm_num [shifted]
  · norm_num [shifted]

/-- The two individual maxima are zero at opposite corners of the box. -/
theorem individual_boundary (j : Bool) :
    IsGreatest (residual (3 / 4) 0 j '' S.inputs) 0 ∧
    residual (3 / 4) 0 j (if j then 1 else -1, -3) = 0 ∧
    ¬ (program (3 / 4) 0).IsFeasible := by
  have hm := individual_max (3 / 4) j
  norm_num at hm
  exact ⟨hm, by cases j <;> norm_num [residual_eq, value], by norm_num [shifted]⟩

/-- Here a nonzero lateral input satisfies both hard inequalities strictly. -/
theorem interior :
    (∀ j, 0 < residual (-1 / 2) 0 j (1 / 3, -3)) ∧
    (program (-1 / 2) 0).Feasible ((1 / 3, -3), 3) := by
  have hr (j : Bool) : 0 < residual (-1 / 2) 0 j (1 / 3, -3) := by
    cases j <;> norm_num [residual_eq, value]
  refine ⟨hr, BarrierQP.feasible_iff.mpr ⟨?_, fun j ↦ mem_cbfRow_iff.mpr (hr j).le, ?_⟩⟩
  · norm_num [S, box]
  · change -(-3 : ℝ) - 0 ≤ 3
    norm_num

/-- At the joint threshold the same two hard rows force a single input. -/
theorem unique_input (u : Plane) : u ∈ (program 0 0).hard ↔ u = (0, -3) := by
  change u ∈ jointInputs S.inputs (fun j ↦ (hard 0 0 j).inputs) ↔ _
  rw [mem_jointInputs]
  constructor
  · rintro ⟨hu, hr⟩
    apply (best_common 0 hu).mp
    refine le_antisymm ((common_max 0).2 ⟨u, hu, rfl⟩) ?_
    rw [mul_zero]
    exact le_min (mem_cbfRow_iff.mp (hr false)) (mem_cbfRow_iff.mp (hr true))
  · rintro rfl
    refine ⟨by norm_num [S, box], fun j ↦ mem_cbfRow_iff.mpr ?_⟩
    change 0 ≤ residual 0 0 j (0, -3)
    norm_num [residual_eq, value]

theorem boundary_decision (u : Plane) (δ : ℝ) :
    (program 0 0).Feasible (u, δ) ↔ u = (0, -3) ∧ 3 ≤ δ := by
  change u ∈ (program 0 0).hard ∧ -u.2 - 0 ≤ δ ↔ _
  rw [unique_input]
  exact and_congr_right fun hu ↦ by simp [hu]

/-- The free slack is at least three. The quadratic cost selects exactly three. -/
theorem boundary_optimal (u : Plane) (δ : ℝ) :
    (program 0 0).IsOptimal (u, δ) ↔ u = (0, -3) ∧ δ = 3 := by
  have hbest : (program 0 0).Feasible ((0, -3), 3) :=
    (boundary_decision _ _).mpr ⟨rfl, le_rfl⟩
  constructor
  · intro h
    obtain ⟨rfl, hδ⟩ := (boundary_decision _ _).mp h.1
    have hh := h.2 _ hbest
    change 0 ^ 2 + (-3) ^ 2 + 1 * δ ^ 2 ≤ (0 : ℝ) ^ 2 + (-3) ^ 2 + 1 * 3 ^ 2 at hh
    exact ⟨rfl, by nlinarith [sq_nonneg (δ - 3)]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨hbest, ?_⟩
    rintro ⟨v, e⟩ hv
    obtain ⟨rfl, he⟩ := (boundary_decision _ _).mp hv
    change 0 ^ 2 + (-3) ^ 2 + 1 * 3 ^ 2 ≤ (0 : ℝ) ^ 2 + (-3) ^ 2 + 1 * e ^ 2
    nlinarith [sq_nonneg (e - 3)]

end
end IntegralDemo.OpposedRows
