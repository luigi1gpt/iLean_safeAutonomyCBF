module

import ILeanSafeAutonomyCBF
import all IntegralDemo.HardLimits
import Mathlib.Tactic.NormNum

/-! # A joint controller on the safety boundary

Reuse the disturbed plant and the input reference from HardLimits. The
state target is fixed at 1, while the planned state moves. The input
reference 1 is admissible even at the boundary and cancels the disturbance.
The sampled proof uses two half-unit holds and does not use a derivative
across the join.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.FreeOCP SafeAutonomyCBF.FreeOCP.Tracking
open IntegralDemo.HardLimits SampledData

namespace IntegralDemo.JointController

noncomputable section

def spec : OCBFSpec ℝ Unit Unit where
  rows := rows
  output := ContinuousLinearMap.id ℝ ℝ
  target _ := 1
  rate := 1
  rate_pos := one_pos
  weight := 1
  nonneg := zero_le_one
  softBudget _ := 1
  hardBudget _ := 1

theorem feasible (t : ℝ) : (ref.ocbf spec t 1).IsFeasible :=
  (ref.ocbf_isFeasible_iff spec t 1).mpr ⟨1, joint t⟩

theorem reference_pair (t : ℝ) : (ref.ocbf spec t 1).Feasible (1, 0) := by
  refine (ref.ocbf_feasible_iff spec t 1 1 0).mpr ⟨joint t, ?_⟩
  simp [softInputs, spec, MovingTarget.error]

theorem matrix (t : ℝ) : ∀ i, ((1, 0) : ℝ × ℝ) ∈ (ocbfDecisionRow plant spec t 1 i).inputs :=
  (ref.ocbf_matrix_iff spec t 1 _).mp (reference_pair t)

theorem quadratic (t : ℝ) :
    (ref.ocbf spec t 1).IsQuadraticProgram ((Unit × Bool) ⊕ Option (HardRow Unit Unit)) :=
  ref.ocbf_isQP spec t 1

theorem attained (t : ℝ) : (ref.ocbf spec t 1).HasUniqueOptimum :=
  ref.ocbf_hasUniqueOptimum spec t 1 (InputBox.isCompact_scalar (-1) 1) (feasible t) one_pos

theorem unique (t : ℝ) : ∀ z, (ref.ocbf spec t 1).IsOptimal z ↔ z = (1, 0) :=
  ref.ocbf_exact_unique spec t 1 one_pos (reference_pair t)

theorem global : ref.JointOptimal spec held 0 ∧ ref.jointCost spec held 0 = 0 :=
  ref.jointOptimal_exact spec held execution (fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ rfl) (fun t _ ↦ reference_pair t)

theorem chain : plant.HardChainOn spec.rows held :=
  plant.unitLinear_chain held (fun _ ↦ by norm_num [plant])
    (InputBox.mem_scalar.mpr (by norm_num [plant]))

theorem lower : plant.LowerProjections spec.rows held ref.w := by
  intro j i hi
  change i + 1 < HardSpec.unitLinear.order j at hi
  rw [HardSpec.unitLinear_order] at hi
  omega

theorem budget (t : ℝ) : ‖ref.w t‖ ≤ spec.hardBudget t := by norm_num [ref, spec]

theorem physical : ref.Physical held :=
  Joint.physical global.1.1.1 chain lower (fun t _ ↦ budget t)

theorem reserve (a d : ℝ) (j : HardRow Unit Unit) :
    HasHoldMargin a d (ocbfReserve plant spec held.x 1 j) := by
  refine ⟨0, le_rfl, ?_, fun t _ ↦ ?_⟩
  · rw [zero_mul]
    exact sub_nonneg.mpr (margin a j)
  · rw [zero_mul, sub_zero]
    simp only [ocbfReserve, spec, rows, held, plant.hardValue_unitLinear,
      plant.hardGradient_unitLinear, le_refl]

theorem restart : let Q := ref.ocbf spec (1 / 2) 1
    Q.Feasible (1, Q.bestSlack 1) :=
  ocbf_restart (x := held.x) (by norm_num) (reference_pair 0) (reserve 0 (1 / 2))

def schedule := Schedule.periodic 0 (1 / 2) (by norm_num)

theorem run : ref.OCBFRun spec schedule 2 held (fun _ ↦ (1, 0)) := by
  refine ⟨by norm_num [schedule, Schedule.periodic, plant],
    by norm_num [schedule, Schedule.periodic, held], rfl, rfl, fun _ _ ↦ rfl, ?_,
    fun n _ _ ↦ (unique (schedule.tick n) _).mpr rfl, fun _ _ _ ↦ reserve _ _⟩
  intro n _ t _
  change HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) (0 + 1 + -1)
    (Icc (schedule.tick n) (schedule.tick (n + 1))) t
  rw [zero_add, add_neg_cancel]
  exact (hasDerivAt_const _ _).hasDerivWithinAt

theorem restarts : ∀ n ≤ 2, (ref.ocbf spec (schedule.tick n) 1).IsFeasible :=
  run.recursive (feasible 0)

theorem intersample : ∀ t ∈ Icc plant.t₀ held.T,
    (∀ j, 0 ≤ plant.b j (held.x t)) ∧ held.x t ∈ plant.states.inputs :=
  run.safe (feasible 0) chain lower (fun t _ ↦ budget t)

end

end IntegralDemo.JointController
