module

import ILeanSafeAutonomyCBF.Learning.FeedbackTraining
import Mathlib.Tactic.NormNum

/-!
# Counterexamples 93 and 94. Feedback training on four draws per round

These examples test the logic of the training loop with a fixed abstract
one-call oracle, independently of any dynamics. Each partition below is
possible under a uniform half split. Equal sizes alone do not specify a
probability law. Every returned classifier fits its training rows exactly.
-/

open SafeAutonomyCBF.Learning.Feedback

namespace FeedbackTrainingCounterexample

noncomputable section

def verdict (i : ℕ) : ℤ := if i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 then -1 else 1

def b : Batch ℕ ℕ where
  pool := {0, 1, 2, 3}
  rows := {0, 1, 2, 3}
  state := id
  sign := verdict
  queries _ := 1

def P : Protocol ℕ ℕ (ℕ → ℝ) where
  safe _ := True
  score := id
  label _ x ℓ q := ℓ = verdict x ∧ q = 1
  unbiased _ u v := u.card = 2 ∧ v.card = 2
  fit d H := ∀ a ∈ d, (0 ≤ H a.2.1 ↔ a.2.2 = 1)
  ε := 1 / 2
  positive := by norm_num

def old (_ : ℕ) : ℝ := 1

def new (x : ℕ) : ℝ := if x = 0 ∨ x = 3 then -1 else 1

theorem no_stop : b.HasRate (1 / 2) ∧ ¬ b.Stops P.ε := by
  norm_num [Batch.HasRate, Batch.stops_iff, Batch.failures, Batch.calls, b, P, verdict,
    Finset.filter_insert, Finset.filter_singleton]

theorem original : P.Recorded none b := by
  constructor <;> norm_num [b, P, Checked, verdict]

theorem retained : P.Recorded (some old) b := by
  constructor <;> norm_num [b, P, Checked, old, verdict]

def initial : Batch ℕ ℕ := {b with pool := {4, 5, 6, 7}, rows := {4, 5, 6, 7}}

/-- The old model can be fitted without ever seeing a point in the
comparison batch, including its test rows. -/
theorem warmup : Disjoint initial.pool b.pool ∧ ¬ initial.Stops P.ε ∧
    P.Round none initial (some old) := by
  refine ⟨by simp [initial, b], ?_, ⟨?_, ⟨4, by simp [initial]⟩, fun _ ↦
    ⟨{5, 7}, {4, 6}, old, ?_⟩⟩⟩
  · norm_num [Batch.stops_iff, P, initial, b, Batch.calls, Batch.failures, verdict,
      Finset.filter_insert, Finset.filter_singleton]
  · constructor <;> norm_num [initial, b, P, Checked, verdict]
  norm_num [P, Batch.Split, Batch.observations, initial, b, old, verdict, Finset.subset_iff]
  rintro _ _ _ (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h

/-- Counterexample 93. Both signs occur in each half of the replacement
round. The new surface fits both training rows, loses a correct decision
on the fixed test set, and rejects a strictly larger subset of that set. -/
theorem accuracy_and_shrinkage_fail :
    P.Round (some old) b (some new) ∧
    b.HasAccuracy {0, 1} new 1 ∧ b.HasAccuracy {2, 3} old (1 / 2) ∧
    b.HasAccuracy {2, 3} new 0 ∧
    {x ∈ ({2, 3} : Set ℕ) | old x < 0} ⊂ {x ∈ ({2, 3} : Set ℕ) | new x < 0} := by
  refine ⟨⟨retained, ⟨0, by simp [b]⟩, fun _ ↦ ⟨{0, 1}, {2, 3}, new, ?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · norm_num [P, Batch.Split, Batch.observations, b, new, verdict, Finset.subset_iff]
    rintro _ _ _ (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) <;> norm_num
  · rw [Batch.HasAccuracy, Batch.correct, Finset.filter_insert, Finset.filter_singleton]
    norm_num [b, new, verdict, Finset.subset_iff]
  · norm_num [Batch.HasAccuracy, Batch.correct, b, old, verdict, Finset.subset_iff,
      Finset.filter_insert, Finset.filter_singleton]
  · rw [Batch.HasAccuracy, Batch.correct, Finset.filter_insert, Finset.filter_singleton]
    norm_num [b, new, verdict, Finset.subset_iff]
  · refine ⟨fun _ hx ↦ (not_lt_of_ge zero_le_one hx.2).elim, fun h ↦ ?_⟩
    exact not_lt_of_ge zero_le_one (h (show 3 ∈ {x ∈ ({2, 3} : Set ℕ) | new x < 0}
      by norm_num [new])).2

def gate (x : ℕ) : ℝ := if x = 0 ∨ x = 2 then -1 else 1

def screened : Batch ℕ ℕ := {b with rows := {1, 3}}

/-- Counterexample 94. A gate can remove every failed draw without
changing the oracle on any point. The very next batch then stops. -/
theorem early_stop :
    P.Round none b (some gate) ∧ ¬ b.Stops P.ε ∧
    P.Round (some gate) screened none ∧ screened.HasRate 0 ∧ screened.Stops P.ε ∧
    screened.pool = b.pool ∧ b.failures = {0, 2} ∧ Disjoint screened.rows b.failures := by
  have he : screened.Stops P.ε := by
    norm_num [Batch.stops_iff, P, screened, b, Batch.calls, Batch.failures, verdict,
      Finset.filter_insert, Finset.filter_singleton]
  refine ⟨⟨original, ⟨0, by simp [b]⟩, fun _ ↦ ⟨{1, 3}, {0, 2}, gate, ?_⟩⟩, no_stop.2,
    ⟨?_, ⟨1, by simp [screened]⟩, fun h ↦ (h he).elim⟩, ?_, he, rfl, ?_, ?_⟩
  · norm_num [P, Batch.Split, Batch.observations, b, gate, verdict, Finset.subset_iff]
    rintro _ _ _ (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) <;> norm_num
  · constructor <;> norm_num [screened, b, P, Checked, gate, verdict]
  all_goals norm_num [Batch.HasRate, Batch.calls, Batch.failures, screened, b, verdict,
    Finset.filter_insert, Finset.filter_singleton]

def repeatModel (n : ℕ) : Option (ℕ → ℝ) := if n = 0 then none else some old

theorem first : P.Round none b (some old) := by
  refine ⟨original, ⟨0, by simp [b]⟩, fun _ ↦ ⟨{1, 3}, {0, 2}, old, ?_⟩⟩
  norm_num [P, Batch.Split, Batch.observations, b, old, verdict, Finset.subset_iff]
  rintro _ _ _ (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h

/-- A different fit on the very same first training rows retains all
draws forever. The constant rate is exactly the strict threshold. -/
theorem no_termination :
    repeatModel 0 = none ∧ (∀ n, P.Round (repeatModel n) b (repeatModel (n + 1))) ∧
    ¬ ∃ n, P.Run repeatModel (fun _ ↦ b) n := by
  refine ⟨rfl, ?_, fun ⟨_, h⟩ ↦ no_stop.2 h.2.2.2⟩
  rintro (_ | n)
  · exact first
  · exact ⟨retained, first.nonempty, first.update⟩

end
end FeedbackTrainingCounterexample
