module

import ILeanSafeAutonomyCBF.Learning.FeedbackReplay
import all Tests.Counterexamples.FeasibilityOCP
import all Tests.Counterexamples.AugmentedQP
import all Tests.Counterexamples.EqualOrderQP
import Mathlib.Tactic.NormNum

/-!
# Evidence for feedback labels using both versions of counterexample 92
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem

namespace AugmentedFeedbackTest

noncomputable section

section EqualOrder

open EqualOrderQPCounterexample

/-- The old model uses the physical output, the new one multiplies it by exp(v).
Both fit all original labels, including all boundary points. -/
def B : StateClassifier State Unit :=
  O.byFamily (fun _ ↦ id) (fun _ ↦ b) (fun _ ↦ 1) (fun _ _ ↦ id)

theorem same_acceptance : B.accepted = C.accepted := by
  ext z
  change (∀ _ : Unit, 0 ≤ z.1) ↔ ∀ _ : Unit, 0 ≤ H z
  simp only [score]

theorem old_feasible (t : ℝ) (z : State) (hz : 0 ≤ z.1) :
    (O.augmented () B (t, z)).IsFeasible := by
  have hu : (0 : Input) ∈ S.inputs := (inputs 0).mpr (by norm_num)
  refine Online.augmented_isFeasible_iff.mpr ⟨0, ⟨hu, fun _ ↦ ⟨hu, ?_⟩⟩, ?_⟩
  · change 0 ≤ S.autonomousValue b (fun _ ↦ id) 1 z 0
    rw [autonomousValue, Nat.sub_self, Finset.sum_range_zero, add_zero, map_zero, add_zero]
    change 0 ≤ fderiv ℝ b z (0, drift z.1) + z.1
    simpa [db] using hz
  · rintro ⟨⟩
    simpa [physical] using hz

/-- All three calls pass their respective screens. The last one fails even
though neither the predicted positive set nor the physical plant changed. -/
theorem replacement_changes_label :
    B.accepted = C.accepted ∧
    Feedback.Checked (fun z ↦ 0 ≤ b z) (fun D : StateClassifier State Unit ↦ D.H ())
      (O.feedbackLabel () 1) none (1, 0) 1 1 ∧
    Feedback.Checked (fun z ↦ 0 ≤ b z) (fun D : StateClassifier State Unit ↦ D.H ())
      (O.feedbackLabel () 1) (some B) (1, 0) 1 1 ∧
    Feedback.Checked (fun z ↦ 0 ≤ b z) (fun D : StateClassifier State Unit ↦ D.H ())
      (O.feedbackLabel () 1) (some C) (1, 0) (-1) 1 := by
  refine ⟨same_acceptance, ⟨Feedback.admitted_none.mpr zero_le_one, .inl rfl, Nat.zero_lt_one, ?_⟩,
    ⟨Feedback.admitted_some.mpr ⟨zero_le_one, zero_le_one⟩, .inl rfl, Nat.zero_lt_one, ?_⟩,
    ⟨Feedback.admitted_some.mpr ⟨zero_le_one, (score _).mpr zero_le_one⟩,
      .inr rfl, Nat.zero_lt_one, ?_⟩⟩
  · exact Online.feedbackLabel_one_iff.mpr ⟨rfl, .inl ⟨rfl, (original _ _).mpr zero_le_one⟩⟩
  · exact Online.feedbackLabel_one_iff.mpr ⟨rfl, .inl ⟨rfl, old_feasible _ _ zero_le_one⟩⟩
  · exact Online.feedbackLabel_one_iff.mpr ⟨rfl, .inr ⟨rfl, conflict _⟩⟩

end EqualOrder

section MixedOrder

open FeasibilityOCPCounterexample AugmentedQPCounterexample

/-- The depth can be arbitrarily large. Each successful label pays for
every decision. No final hold is required by the label definition. -/
theorem positive (n : ℕ) :
    O.feedbackLabel () (n + 1) (some C) (3, 0) 1 (n + 1) := by
  have h0 : O.τ.tick 0 = 0 := by simp [O, SampledData.Schedule.periodic]
  obtain ⟨x, y, hx, he, ho, _⟩ :=
    (optimal_execution_iff O.τ h0 (3, 0)).mpr (by simpa using threshold_bounds.2.le)
  exact ⟨n, Nat.lt_succ_self _, rfl, ⟨x, y⟩, h0.symm ▸ hx, fun i _ ↦ ho i,
    fun i _ ↦ he.execution.solution i, .inl ⟨rfl, rfl, _, (ho n).1⟩⟩

/-- A longer look-ahead budget cannot delay a real first-call failure. -/
theorem early_failure (n : ℕ) :
    O.feedbackLabel () (n + 1) (some C) witness (-1) 1 := by
  refine ⟨0, Nat.succ_pos n, rfl, ⟨fun _ ↦ witness, fun _ ↦ 0⟩, rfl, by simp, by simp,
    .inr ⟨rfl, ?_⟩⟩
  change ¬ (Q _ witness).IsFeasible
  rw [exact_augmented]
  simpa [witness] using threshold_bounds.1.not_ge

example (n : ℕ) : ¬ O.feedbackLabel () 0 (some C) witness (-1) n := by
  intro h
  exact (Online.feedbackLabel_calls h).1.not_ge (Online.feedbackLabel_calls h).2.1

end MixedOrder

end

end AugmentedFeedbackTest
