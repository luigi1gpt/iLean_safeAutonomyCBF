module

import ILeanSafeAutonomyCBF.Learning.ReplayDiagnosis
import ILeanSafeAutonomyCBF.Dynamics.ConstantInput
import all Tests.Online
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Nine diagnoses on the SP1 integrator

The same screened initial state 4 illustrates a wrong record, missing
score and missed target. A second required decision after the optimal
hold from state 1 supplies a genuine QP failure.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning OnlineChecks

namespace ReplayDiagnosisTests

noncomputable section

private theorem valid (a : ℝ) : (O a).Valid θ := fun _ _ _ ↦ ⟨zero_lt_one, le_rfl⟩

private theorem four : (O 4).Solves θ (run 4) := solves (by norm_num) le_rfl

private theorem start (a : ℝ) : (run a).x ((O a).τ.tick 0) = (O a).initial := by
  rw [tick]
  change a - _ = a
  norm_num

/-- A zero scale is rejected even if the recorded initial state is correct. -/
theorem outside :
    (O 4).Diagnosis () (fun _ ↦ run 4) (fun _ ↦ 1) univ false (0, 1) .outside := by
  apply Online.Diagnosis.outside
  intro h
  exact (lt_irrefl (0 : ℝ)) (h.1 () 0 Nat.zero_lt_one).1

/-- A raw activation score of 1 on a record starting at 1 cannot validate a
problem whose actual initial state is 4. The true problem has a full solution. -/
theorem wrong_start :
    let A := (O 4).offline () (fun _ ↦ run 1) (fun _ ↦ 1) univ false
    (A.observe θ).Score 1 ∧
      (O 4).Diagnosis () (fun _ ↦ run 1) (fun _ ↦ 1) univ false θ .wrongStart ∧
      ¬ A.success θ ∧ (O 4).Feasible θ := by
  intro A
  have bad : (run 1).x ((O 4).τ.tick 0) ≠ (O 4).initial := by
    rw [tick]
    change 1 - _ ≠ (4 : ℝ)
    norm_num
  have h : (O 4).Diagnosis () (fun _ ↦ run 1) (fun _ ↦ 1) univ false θ .wrongStart :=
    .wrongStart ⟨valid _, four.screened⟩ bad
  refine ⟨?_, h, (Online.diagnosis_failed_iff.mpr ⟨_, h, trivial⟩).2, _, four⟩
  change ((O 4).sampled () θ (run 1) 1).Score 1
  refine ⟨0, ⟨⟨⟨0, Nat.zero_lt_one, by simp [tick]⟩, ?_⟩, ?_⟩, ?_⟩
  · change (O 4).value θ () (0, 1 - 0) 0 = 0
    rw [row]
    norm_num
  · rintro t ⟨⟨n, _, rfl⟩, _⟩
    rw [tick]
    exact mul_nonneg (Nat.cast_nonneg _) (by norm_num)
  · exact sub_zero 1

/-- The complete replay from 4 passes even though no grid observation is active. -/
theorem unscored :
    let A := (O 4).offline () (fun _ ↦ run 4) (fun _ ↦ 1) univ false
    (O 4).Diagnosis () (fun _ ↦ run 4) (fun _ ↦ 1) univ false θ .noScore ∧
      A.success θ ∧ (¬ ∃ d, A.Verified (θ, d)) ∧ ¬ (O 4).QPFailure θ (run 4) 0 := by
  intro A
  have h : (O 4).Diagnosis () (fun _ ↦ run 4) (fun _ ↦ 1) univ false θ .noScore :=
    .noScore ⟨valid _, four.screened⟩ ⟨rfl, four, mem_univ _⟩ (no_grid_score (by norm_num))
  obtain ⟨_, ok, none⟩ := Online.diagnosis_noScore_iff.mp h
  refine ⟨h, ok, ?_, fun hf ↦ hf.not_solves four⟩
  rintro ⟨d, hd⟩
  exact none ⟨d, hd.2.2⟩

/-- Only change the terminal target. The same optimal hold ends at 2. -/
theorem missed_target :
    (O 4).Diagnosis () (fun _ ↦ run 4) (fun _ ↦ 1) {0} false θ .missedTarget ∧
      (O 4).Solves θ (run 4) ∧ ¬ (O 4).QPFailure θ (run 4) 0 := by
  refine ⟨.missedTarget (valid _) rfl four ?_, four, fun hf ↦ hf.not_solves four⟩
  change (run 4).x ((O 4).τ.tick 1) ∉ ({0} : Set ℝ)
  norm_num [tick, run]

/-- An empty prefix has a feasible next decision, so it is only incomplete. -/
theorem truncated :
    (O 4).Diagnosis () (fun _ ↦ run 4) (fun _ ↦ 0) univ false θ .truncated := by
  have h := four.optimal 0 Nat.zero_lt_one
  exact .truncated (valid _) ⟨Nat.zero_le _, four.screened, four.start,
    fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    Nat.zero_lt_one ⟨_, h.1⟩

theorem overrun :
    (O 4).Diagnosis () (fun _ ↦ run 4) (fun _ ↦ 2) univ false θ .overrun :=
  .overrun ⟨valid _, four.screened⟩ (start 4) (by decide)

/-- Right initial state and optimizer, wrong trajectory. -/
def frozen : Trial ℝ ℝ := { run 4 with x := fun _ ↦ 4 }

theorem invalid_trace :
    (O 4).Diagnosis () (fun _ ↦ frozen) (fun _ ↦ 1) univ false θ .invalidTrace := by
  refine .invalidTrace ⟨valid _, four.screened⟩ rfl le_rfl ?_
  intro h
  have he := ControlAffineSystem.constantInput_unique (h.ode 0 Nat.zero_lt_one)
    (four.ode 0 Nat.zero_lt_one) (h.start.trans four.start.symm)
  have hv := he (right_mem_Icc.mpr ((O 4).τ.strict (Nat.lt_succ_self 0)).le)
  norm_num [tick, run, frozen] at hv

theorem scored :
    (O 3).Diagnosis () (fun _ ↦ run 3) (fun _ ↦ 1) univ true θ (.scored 1) :=
  Online.diagnosis_scored_iff.mpr (verified_score (by norm_num) le_rfl)

/-- Extend the horizon of counterexample 87 by one required decision. -/
def longer : Online (ℝ × ℝ) ℝ ℝ Unit := { O 1 with steps := 2 }

theorem qp_failure : longer.QPFailure θ (run 1) 1 := by
  have h := optimal_unsafe.1
  refine ⟨valid 1, ⟨by decide, h.screened, h.start, h.optimal, h.ode⟩, by decide, ?_⟩
  rw [Online.isFeasible_iff]
  rintro ⟨u, hu, hrow⟩
  specialize hrow ()
  change 0 ≤ (O 1).value θ () ((O 1).τ.tick 1, (run 1).x ((O 1).τ.tick 1)) u at hrow
  rw [row, tick] at hrow
  norm_num [run] at hrow
  linarith [show u ≤ 1 from hu.2]

/-- The next QP is infeasible despite a valid first hold and an available raw score. -/
theorem next_infeasible :
    let A := longer.offline () (fun _ ↦ run 1) (fun _ ↦ 1) univ true
    longer.Diagnosis () (fun _ ↦ run 1) (fun _ ↦ 1) univ true θ .qpInfeasible ∧
      (A.observe θ).Score 1 ∧ ¬ A.success θ ∧
      ¬ ∃ u ∈ longer.S.inputs, ∀ j,
        0 ≤ longer.value θ j (longer.τ.tick 1, (run 1).x (longer.τ.tick 1)) u := by
  intro A
  have h : longer.Diagnosis () (fun _ ↦ run 1) (fun _ ↦ 1) univ true θ .qpInfeasible :=
    Online.diagnosis_qp_iff.mpr qp_failure
  exact ⟨h, (verified_score (a := 1) le_rfl (by norm_num)).2.2,
    (Online.diagnosis_failed_iff.mpr ⟨_, h, trivial⟩).2, qp_failure.no_common_input⟩

/-- The unscored and missed-target diagnoses exclude QP failures on those exact records. -/
theorem exclusive :
    ¬ (O 4).Diagnosis () (fun _ ↦ run 4) (fun _ ↦ 1) univ false θ .qpInfeasible ∧
    ¬ (O 4).Diagnosis () (fun _ ↦ run 4) (fun _ ↦ 1) {0} false θ .qpInfeasible := by
  constructor
  · intro h
    cases unscored.1.unique h
  · intro h
    cases missed_target.1.unique h

end

end ReplayDiagnosisTests
