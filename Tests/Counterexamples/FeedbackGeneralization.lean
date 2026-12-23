module

import all Tests.FeedbackRounds
import all Tests.FeedbackPlant
import all Tests.Counterexamples.StateLabels
import ILeanSafeAutonomyCBF.Learning.FeedbackGuarantee
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Counterexample 112. A real first stop misses an interval of failures

One-call labels, equal call and sample rates, exact prediction of the base
problem and a genuine update still leave unseen admitted states at which
the augmented QP is infeasible. A single extra draw changes the stop.
-/

open Set SafeAutonomyCBF.Learning SafeAutonomyCBF.Learning.Feedback
open FeedbackPlant FeedbackRounds
open StateLabelsCounterexample (O)

namespace FeedbackGeneralization

noncomputable section

theorem first_stop (n : ℕ) : protocol.Run models data n ↔ n = 1 := by
  refine ⟨fun h ↦ h.unique_index run, ?_⟩
  rintro rfl
  exact Protocol.run_one_iff.mpr ⟨rfl, first_round, first_no_stop, second_round, second_stop⟩

theorem reports :
    first.report 1 = some ⟨3, 0, 3, 1, 3, 1, 1 / 3, 1 / 3⟩ ∧
    second.report 1 = some ⟨3, 1, 2, 0, 2, 1, 0, 0⟩ := by
  rw [Batch.report, Batch.report, first_counts.1, first_counts.2, second_counts.1, second_counts.2]
  norm_num [first, second]

/-- The stopped batch does certify the two states it covers. -/
theorem covered :
    ∀ x ∈ ({2, 3} : Set ℝ), (O.augmented () C (O.τ.tick 0, x)).IsFeasible := by
  apply Online.feasible_of_stopped_pool
    (show protocol.label = O.feedbackLabel () 1 from rfl) second_recorded
    ⟨4, by simp [second]⟩ _ second_stop
  · intro x hx
    rcases hx with rfl | hx
    · exact ⟨4, by simp [second], rfl,
        admitted_some.mpr (by change (0 : ℝ) ≤ 2 ∧ 0 ≤ 2 - 1; norm_num)⟩
    · obtain rfl : x = 3 := hx
      exact ⟨5, by simp [second], rfl,
        admitted_some.mpr (by change (0 : ℝ) ≤ 3 ∧ 0 ≤ 3 - 1; norm_num)⟩
  · change (1 / 3 : ℝ) * second.rows.card ≤ 1
    norm_num [second]

def Unseen (x : ℝ) : Prop :=
  (∀ i ∈ first.pool, first.state i ≠ x) ∧ (∀ i ∈ second.pool, second.state i ≠ x)

theorem missed {x : ℝ} (hx : x ∈ Ico (1 : ℝ) 2) : Unseen x := by
  obtain ⟨h1, h2⟩ := hx
  norm_num [Unseen, first, second]
  repeat' first | constructor | linarith

/-- Each side is a real QP label with the indicated model. The left endpoint
is admitted by the non-strict screen. At the right endpoint u = 1 works. -/
theorem reversal_iff (x : ℝ) :
    (Unseen x ∧ Admitted protocol.safe protocol.score (some C) x ∧
      O.feedbackLabel () 1 none x 1 1 ∧ O.feedbackLabel () 1 (some C) x (-1) 1) ↔
      x ∈ Ico (1 : ℝ) 2 := by
  rw [Online.feedbackLabel_one_iff, Online.feedbackLabel_one_iff]
  constructor
  · rintro ⟨_, ha, ⟨_, ⟨_, hp⟩ | ⟨h, _⟩⟩, ⟨_, ⟨h', _⟩ | ⟨_, hn⟩⟩⟩
    all_goals first | exact (gap_iff _).mp ⟨hp, ha, hn⟩ | contradiction
  · intro hx
    obtain ⟨hp, ha, hn⟩ := (gap_iff _).mpr hx
    exact ⟨missed hx, ha, ⟨rfl, .inl ⟨rfl, hp⟩⟩, rfl, .inr ⟨rfl, hn⟩⟩

/-- A trained, held-out-tested, globally base-exact model stops with zero
failures. Its deployed problem fails even at a strictly positive score. -/
theorem counterexample112 :
    (∀ n, protocol.Run models data n ↔ n = 1) ∧
    protocol.fit (first.observations {0, 1}) C ∧ first.HasAccuracy {2} (protocol.score C) 1 ∧
    C.Exact {x | (O.problem () (O.τ.tick 0, x)).IsFeasible} ∧
    second.failures = ∅ ∧ second.Stops protocol.ε ∧
    Unseen (3 / 2) ∧ 0 < protocol.score C (3 / 2) ∧
    (O.problem () (O.τ.tick 0, 3 / 2)).IsFeasible ∧
    Admitted protocol.safe protocol.score (some C) (3 / 2) ∧
    ¬ (O.augmented () C (O.τ.tick 0, 3 / 2)).IsFeasible := by
  refine ⟨first_stop, first_fit, first_accuracy, exact_base _, second_counts.1, second_stop,
    missed (by norm_num), ?_, witness⟩
  change (0 : ℝ) < 3 / 2 - 1
  norm_num

/-- Keep the trained model and the threshold fixed. Probe the missed region
in an alternative second batch, without fitting to the extra observation. -/
def probe : Batch ℕ ℝ where
  pool := insert 6 second.pool
  rows := insert 6 second.rows
  state i := if i = 6 then 3 / 2 else second.state i
  sign i := if i = 6 then -1 else second.sign i
  queries i := if i = 6 then 1 else second.queries i

theorem probe_recorded : protocol.Recorded (some C) probe := by
  constructor
  · intro i hi ha
    by_cases h : i = 6
    · simp [probe, h]
    · simp only [probe, Finset.mem_insert, h, false_or, ite_false] at hi ha ⊢
      exact second_recorded.mem_iff.mpr ⟨hi, ha⟩
  · intro i hi
    by_cases h : i = 6
    · subst i
      exact ⟨by simp [probe], witness.2.1, .inr rfl, Nat.zero_lt_one,
        ((reversal_iff _).mpr (by norm_num : (3 / 2 : ℝ) ∈ Ico 1 2)).2.2.2⟩
    · simp only [probe, Finset.mem_insert, h, false_or, ite_false] at hi ⊢
      exact second_recorded.valid i hi

theorem probe_no_stop : probe.HasRate (1 / 3) ∧ ¬ probe.Stops protocol.ε := by
  have hc := Online.recorded_one_calls
    (show protocol.label = O.feedbackLabel () 1 from rfl) probe_recorded
  have hf : probe.failures = {6} := by decide
  have hr : probe.HasRate (1 / 3) := by
    rw [Batch.HasRate, hf, hc]
    norm_num [probe, second]
  refine ⟨hr, ?_⟩
  rintro ⟨r, h, hlt⟩
  exact (hr.2.symm.trans h.2).not_gt hlt

end
end FeedbackGeneralization
