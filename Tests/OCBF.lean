module

import ILeanSafeAutonomyCBF.Synthesis.OCBFGeometry
import all Tests.Counterexamples.OCBFHold
import all Tests.Counterexamples.HardSafety
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Joint controller geometry and the scope of Remark 8.1 -/

open SafeAutonomyCBF SafeAutonomyCBF.FreeOCP SafeAutonomyCBF.FreeOCP.Tracking Set
open Counterexamples.OCBFHold

namespace OCBFGeometry

noncomputable section

theorem matrix : ∀ i, ((-1, 0) : ℝ × ℝ) ∈ (ocbfDecisionRow P C 0 1 i).inputs :=
  (D.ocbf_matrix_iff C 0 1 _).mp ((first_unique _).mpr rfl).1

theorem printed : (-1 : ℝ) ∈ P.box.inputs ∧ ∀ j, 0 ≤ P.printedValue rows j 1 (-1) :=
  (D.ocbf_printed_iff C 0 1 rfl (expansion 0 1) (-1)).mp ⟨0, ((first_unique _).mpr rfl).1⟩

theorem eliminated : (D.ocbf C 0 1).bestSlack (-1) = 0 ∧
    IsMinOn (D.ocbf C 0 1).reducedCost (P.hardInputs rows 0 0 1) (-1) := by
  have h := (D.ocbf_optimal_iff C 0 1 one_pos (-1) 0).mp ((first_unique _).mpr rfl)
  exact ⟨h.1.symm, h.2.2⟩

theorem quadratic :
    (D.ocbf C 0 1).IsQuadraticProgram ((Unit × Bool) ⊕ Option (HardRow Unit Unit)) :=
  D.ocbf_isQP C 0 1

theorem unique : (D.ocbf C 0 1).HasUniqueOptimum :=
  D.ocbf_hasUniqueOptimum C 0 1 (InputBox.isCompact_scalar (-2) 2)
    ⟨_, ((first_unique _).mpr rfl).1⟩ one_pos

def free : OCBFSpec ℝ Unit Unit := { C with weight := 0, nonneg := le_rfl }

theorem unpenalized :
    (D.ocbf free 0 1).HasOptimum ∧ ¬ (D.ocbf free 0 1).HasUniqueOptimum :=
  ⟨D.ocbf_hasOptimum free 0 1 (InputBox.isCompact_scalar (-2) 2)
    ⟨(-1, 0), ((first_unique _).mpr rfl).1⟩, D.ocbf_not_unique_of_zero free 0 1 rfl⟩

def large : OCBFSpec ℝ Unit Unit := { C with hardBudget := fun _ ↦ 3 / 2 }

def small : OCBFSpec ℝ Unit Unit := { large with rows := HardSpec.unitLinear }

theorem inclusion : (D.ocbf small 0 1).hard ⊆ (D.ocbf large 0 1).hard := by
  apply D.ocbf_terminal_mono small 0 1 rows
  · intro j
    rw [order, show small.rows = HardSpec.unitLinear by rfl, HardSpec.unitLinear_order]
  · intro j i hi
    rw [order] at hi
    omega
  · intro j
    rfl
  · rintro (_ | _) <;> norm_num [small, HardSpec.unitLinear, rows]
  · intro j
    rw [order]
    change 0 ≤ P.hardBarrier j 1
    rcases j with _ | _ | _ <;> norm_num [hardBarrier, P, InputBox.scalar]

/-- Lowering the safety gain from 2 to 1 loses joint feasibility at x = 1.
The two models share the same gradients and first-order barriers. -/
theorem gain_boundary : (D.ocbf large 0 1).IsFeasible ∧ ¬ (D.ocbf small 0 1).IsFeasible := by
  rw [ocbf_isFeasible_iff, ocbf_isFeasible_iff]
  constructor
  · refine ⟨-1 / 2, InputBox.mem_scalar.mpr (by norm_num [P, model]), fun j ↦ ?_⟩
    have hg : ‖P.hardGradient rows j 0 1‖ = 1 := by
      rw [hardGradient, order]
      have he := (Counterexamples.HardSafety.computed j 0 1 0).2
      rw [hardGradient_unitLinear] at he
      exact he
    change ‖P.hardGradient rows j 0 1‖ * (3 / 2) ≤ P.hardValue rows j 0 1 (-1 / 2)
    rw [hg, computed]
    rcases j with _ | _ | _ <;> norm_num [signedRow]
  · rintro ⟨u, _, h⟩
    have he (j : HardRow Unit Unit) : 1 * (3 / 2) ≤ Counterexamples.HardSafety.residual j 1 u := by
      have hh : ‖P.hardGradient HardSpec.unitLinear j 0 1‖ * (3 / 2) ≤
          P.hardValue HardSpec.unitLinear j 0 1 u := h j
      have hc := Counterexamples.HardSafety.computed j 0 1 u
      rw [hardGradient_unitLinear, hardValue_unitLinear] at hh hc
      rw [← hc.1]
      exact (show 1 * (3 / 2) = ‖fderiv ℝ (P.hardBarrier j) 1‖ * (3 / 2) from
        congrArg (fun a : ℝ ↦ a * (3 / 2)) hc.2.symm).le.trans hh
    have h₁ := he (.inl ())
    have h₂ := he (.inr (.inl ()))
    norm_num [Counterexamples.HardSafety.residual] at h₁ h₂
    linarith

/-- A nominal check of Remark 8.1. Tighten only the input box, with a
feasible, zero-cost reference adapted to that box. The same initial
state is admissible for both first-order barrier choices. -/
def nominal : FreeOCP ℝ ℝ Unit Unit Unit where
  sys := { model with
    inputs := (InputBox.scalar (-2) (-3 / 2)).inputs
    closed_inputs := InputBox.isClosed_inputs _ }
  box := InputBox.scalar (-2) (-3 / 2)
  inputs_eq := rfl
  states := P.states
  X := univ
  t₀ := 0
  initial := 1
  target := 1 / 4
  b _ := id
  smooth _ := contDiff_id
  C _ u _ := (u - (-3 / 2)) ^ 2
  nonneg _ _ _ := sq_nonneg _

def refPlan : Plan ℝ ℝ := ⟨1 / 2, fun t ↦ 1 + (-3 / 2) * t, fun _ ↦ -3 / 2⟩

def track : nominal.Tracking where
  plan := refPlan
  time := by norm_num [nominal, refPlan]
  high _ := nominal.hardInputs rows 0

def strong : OCBFSpec ℝ Unit Unit := { C with target := fun q ↦ refPlan.x q.1 }

def weak : OCBFSpec ℝ Unit Unit := { strong with rows := HardSpec.unitLinear }

theorem ref_optimal : nominal.IsOptimal 0 refPlan := by
  have hf : nominal.Feasible refPlan := by
    refine ⟨⟨track.time, by norm_num [nominal, refPlan], ?_, ?_, fun _ _ ↦ mem_univ _,
      ?_, ?_⟩, by norm_num [nominal, refPlan]⟩
    · intro t _
      have h := (((hasDerivAt_id' t).const_mul (-3 / 2)).const_add 1)
      simpa [nominal, model, refPlan, ControlAffineSystem.closedLoop] using!
        h.hasDerivWithinAt (s := Icc nominal.t₀ refPlan.T)
    · exact fun _ _ ↦ InputBox.mem_scalar.mpr (by norm_num [refPlan])
    · intro t ht
      change t ∈ Icc (0 : ℝ) (1 / 2) at ht
      apply InputBox.mem_scalar.mpr
      simp only [refPlan]
      constructor <;> linarith [ht.1, ht.2]
    · intro _ t ht
      change t ∈ Icc (0 : ℝ) (1 / 2) at ht
      change 0 ≤ 1 + (-3 / 2) * t
      linarith [ht.2]
  refine ⟨⟨hf, ?_⟩, fun q hq ↦ ?_⟩
  · simp only [FreeOCP.CostIntegrable, nominal, refPlan, sub_self]
    exact intervalIntegrable_const
  · have hz : nominal.cost 0 refPlan = 0 := by simp [FreeOCP.cost, FreeOCP.effort, nominal, refPlan]
    rw [hz, FreeOCP.cost, zero_mul, zero_add]
    exact intervalIntegral.integral_nonneg_of_forall hq.1.time.le fun t ↦ nominal.nonneg _ _ t

/-- A positive nominal weight reduced from 2 to 1 destroys even point
feasibility, with neither disturbance nor robust tightening. -/
theorem nominal_boundary :
    nominal.IsOptimal 0 refPlan ∧ track.w = 0 ∧
    (∀ z, (track.ocbf strong 0 1).IsOptimal z ↔ z = (-3 / 2, 0)) ∧
    ¬ (track.ocbf weak 0 1).IsFeasible := by
  refine ⟨ref_optimal, rfl, track.ocbf_exact_unique strong 0 1 one_pos ?_, ?_⟩
  · rw [ocbf_feasible_iff]
    refine ⟨⟨InputBox.mem_scalar.mpr (by norm_num [track, Tracking.reference, refPlan]),
      fun j ↦ ?_⟩, ?_⟩
    · change _ * 0 ≤ P.hardValue rows j 0 1 (-3 / 2)
      rw [mul_zero, computed]
      rcases j with _ | _ | _ <;> norm_num [signedRow]
    · have he : MovingTarget.error strong.output strong.target (0, 1) = 0 := by
        change (1 : ℝ) - (1 + (-3 / 2) * 0) = 0
        norm_num
      simp [softInputs, he]
  · rw [ocbf_isFeasible_iff]
    rintro ⟨u, hb, h⟩
    have hu : u ≤ -3 / 2 := (InputBox.mem_scalar.mp hb).2
    have hs := h (.inl ())
    change _ * 0 ≤ nominal.hardValue HardSpec.unitLinear (.inl ()) 0 1 u at hs
    rw [mul_zero, hardValue_unitLinear] at hs
    change 0 ≤ fderiv ℝ id (1 : ℝ) (0 + u) + 1 at hs
    simp at hs
    linarith

end

end OCBFGeometry
