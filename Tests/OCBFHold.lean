module

import ILeanSafeAutonomyCBF.Synthesis.OCBFHold
import all Tests.Counterexamples.HardSafety
import all Tests.Counterexamples.OCBFHold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two robust OCBF holds on the plant from counterexample 172

The constant command 3/4 offsets the disturbance −3/4. The safety row
and upper bound use all of the unit budget. Both closed holds meet at 1/2.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.FreeOCP SafeAutonomyCBF.FreeOCP.Tracking
open SampledData

namespace OCBFHold

noncomputable section

theorem exact_step : (2 : ℝ) * (1 / 2) ≤ 1 :=
  (ocbf_hold_margin_iff (by norm_num : (0 : ℝ) ≤ 2)).mpr (.inr ⟨by norm_num, le_rfl⟩)

theorem constant_step (Δ : ℝ) : (0 : ℝ) * Δ ≤ 0 :=
  (ocbf_hold_margin_iff le_rfl).mpr (.inl ⟨rfl, le_rfl⟩)

theorem half_open : HasHoldMargin 0 (1 / 2) (fun t ↦ 1 - 2 * t) := by
  refine ocbf_hold_of_Ico (L := 2) (by norm_num) (by norm_num) (by norm_num)
    (continuousWithinAt_const.sub (continuousWithinAt_const.mul continuousWithinAt_id)) ?_
  intro t _
  simp

open Counterexamples.HardSafety

def tracker : P.Tracking := { D with w := fun _ ↦ -(3 / 4), h := fun _ _ _ ↦ 3 / 4 }

def spec : OCBFSpec ℝ Unit Unit where
  rows := HardSpec.unitLinear
  output := ContinuousLinearMap.id ℝ ℝ
  target _ := 1 / 4
  rate := 1
  rate_pos := one_pos
  weight := 1
  nonneg := zero_le_one
  softBudget _ := 1
  hardBudget _ := 1

def path : Plan ℝ ℝ := ⟨1, fun _ ↦ 1 / 4, fun _ ↦ 3 / 4⟩

def grid := Schedule.periodic 0 (1 / 2) (by norm_num)

def decision (_ : ℕ) : ℝ × ℝ := (3 / 4, 0)

theorem feasible (t : ℝ) : (tracker.ocbf spec t (path.x t)).Feasible (decision 0) := by
  constructor
  · rw [tracker.ocbf_hard]
    change (3 / 4 : ℝ) ∈ P.hardInputs HardSpec.unitLinear 1 t (1 / 4)
    rw [inputs_iff]
    norm_num
  · rw [tracker.ocbf_residual]
    have he : MovingTarget.error spec.output spec.target (t, path.x t) = 0 := sub_self _
    simp [he, decision]

theorem margin (a d : ℝ) (j : HardRow Unit Unit) :
    HasHoldMargin a d (ocbfReserve P spec path.x (3 / 4) j) := by
  have hr (s : ℝ) : ocbfReserve P spec path.x (3 / 4) j s = residual j (1 / 4) (3 / 4) - 1 := by
    change P.hardValue HardSpec.unitLinear j s (1 / 4) (3 / 4) -
      ‖P.hardGradient HardSpec.unitLinear j s (1 / 4)‖ * 1 = _
    rw [(computed ..).1, (computed j s _ (3 / 4)).2, one_mul]
  refine ⟨0, le_rfl, ?_, fun s _ ↦ ?_⟩
  · rw [zero_mul, hr]
    rcases j with _ | _ | _ <;> norm_num [Counterexamples.HardSafety.residual]
  · simp [hr]

theorem during (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    (3 / 4 : ℝ) ∈ P.hardInputs spec.rows 1 t (path.x t) :=
  ocbf_hard_on_hold (x := path.x) (feasible 0) (margin 0 (1 / 2)) t ht

theorem restart : let Q := tracker.ocbf spec (1 / 2) (path.x (1 / 2))
    Q.Feasible (3 / 4, Q.bestSlack (3 / 4)) :=
  ocbf_restart (x := path.x) (by norm_num) (feasible 0) (margin 0 (1 / 2))

theorem run : tracker.OCBFRun spec grid 2 path decision := by
  refine ⟨by norm_num [grid, Schedule.periodic, P], by norm_num [grid, Schedule.periodic, path],
    rfl, rfl, fun _ _ ↦ rfl, ?_, ?_, fun _ _ _ ↦ margin _ _⟩
  · intro n _ t _
    change HasDerivWithinAt (fun _ : ℝ ↦ (1 / 4 : ℝ)) (0 + 3 / 4 + -(3 / 4))
      (Icc (grid.tick n) (grid.tick (n + 1))) t
    rw [zero_add, add_neg_cancel]
    exact (hasDerivAt_const _ _).hasDerivWithinAt
  · intro n _ _
    exact (tracker.ocbf_exact_unique spec _ _ one_pos (feasible (grid.tick n)) _).mpr rfl

theorem initial : (tracker.ocbf spec P.t₀ P.initial).IsFeasible := ⟨_, feasible 0⟩

theorem recursive : (tracker.ocbf spec (grid.tick 2) (path.x (grid.tick 2))).IsFeasible :=
  run.recursive initial 2 le_rfl

theorem active : path.u (grid.tick 1) ∈
    P.hardInputs spec.rows 1 (grid.tick 1) (path.x (grid.tick 1)) :=
  ((run.active initial 1 (by decide)).2 _ (left_mem_Ico.mpr (grid.strict (by decide)))).2

theorem safe : ∀ t ∈ Icc P.t₀ path.T, (∀ j, 0 ≤ P.b j (path.x t)) ∧ path.x t ∈ P.states.inputs := by
  refine run.safe initial (P.unitLinear_chain path (fun _ ↦ by norm_num [P])
    (InputBox.mem_scalar.mpr (by norm_num [P]))) ?_ ?_
  · intro j i hi
    change i + 1 < HardSpec.unitLinear.order j at hi
    rw [HardSpec.unitLinear_order] at hi
    omega
  · intro t _
    norm_num [tracker, spec, Real.norm_eq_abs]

end

open Counterexamples.OCBFHold

/-- For counterexample 174 the linear loss bound attains the exact hard
threshold. At the restart the old input needs a strictly positive slack. -/
theorem refreshed : let Q := D.ocbf C (1 / 2) (held.x (1 / 2))
    ¬ Q.Feasible (-1, 0) ∧ Q.bestSlack (-1) = 9 / 64 ∧ Q.Feasible (-1, 9 / 64) := by
  have hf : (D.ocbf C 0 (held.x 0)).Feasible (-1, 0) := by
    rw [show held.x 0 = 1 by norm_num [held]]
    exact ((first_unique _).mpr rfl).1
  have hm (j : HardRow Unit Unit) : HasHoldMargin 0 (1 / 2) (ocbfReserve P C held.x (-1) j) := by
    have he (s : ℝ) : ocbfReserve P C held.x (-1) j s = signedRow j (1 - s) (-1) := by
      change P.hardValue rows j s (1 - s) (-1) - _ * 0 = _
      rw [computed, mul_zero, sub_zero]
    refine ⟨2, by norm_num, ?_, fun t ht ↦ ?_⟩
    · rw [he]
      rcases j with _ | _ | _ <;> norm_num [signedRow]
    · rw [he, he]
      rcases j with _ | _ | _ <;> simp only [signedRow] <;> linarith [ht.1]
  have hs : (D.ocbf C (1 / 2) (held.x (1 / 2))).bestSlack (-1) = 9 / 64 := by
    change max 0 ((D.ocbf C (1 / 2) (held.x (1 / 2))).residual (held.u (1 / 2))) = _
    rw [held_residual]
    norm_num
  refine ⟨zero_slack_fails (t := 1 / 2) (by norm_num), hs, ?_⟩
  rw [← hs]
  exact ocbf_restart (x := held.x) (by norm_num) hf hm

end OCBFHold
