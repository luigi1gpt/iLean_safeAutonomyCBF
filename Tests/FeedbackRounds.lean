module

import all Tests.FeedbackPlant
import all Tests.Counterexamples.StateLabels
import ILeanSafeAutonomyCBF.Learning.FeedbackReplay
import Mathlib.Tactic.NormNum

/-! # Two rounds with actual one-call QP labels for counterexample 112

Draw identifiers are fresh even though both pools sample the same states.
The chosen split holds out x = 3. The protocol checks a partition size,
without asserting any sampling law or statistical independence.
-/

open SafeAutonomyCBF.Learning SafeAutonomyCBF.Learning.Feedback FeedbackPlant
open StateLabelsCounterexample (O)

namespace FeedbackRounds

noncomputable section

def first : Batch ℕ ℝ where
  pool := {0, 1, 2}
  rows := {0, 1, 2}
  state i := if i = 0 then 0 else if i = 1 then 2 else 3
  sign i := if i = 0 then -1 else 1
  queries _ := 1

/-- The rejected draw has neither a signed verdict nor a solver call. -/
def second : Batch ℕ ℝ where
  pool := {3, 4, 5}
  rows := {4, 5}
  state i := if i = 3 then 0 else if i = 4 then 2 else 3
  sign i := if i = 3 then 0 else 1
  queries i := if i = 3 then 0 else 1

theorem disjoint_pools : Disjoint first.pool second.pool := by
  simp [first, second]

/-- The second pool repeats every physical state under a fresh identifier. -/
theorem same_draws : first.pool.image (· + 3) = second.pool ∧
    ∀ i ∈ first.pool, second.state (i + 3) = first.state i := by
  norm_num [first, second]

theorem discarded : 3 ∈ second.pool ∧ 3 ∉ second.rows ∧ second.queries 3 = 0 := by
  simp [second]

/-- External split predicate, independent of states and labels. -/
def partition (b : Batch ℕ ℝ) (train test : Finset ℕ) : Prop :=
  train.card = 2 ∧ test.card = 1 ∧ train ∪ test = b.rows

/-- Only the supplied observations are visible. Require exactly two training
rows, with the negative state strictly below the positive state. -/
def midpointFit (d : Finset (ℕ × ℝ × ℤ)) (M : StateClassifier ℝ Unit) : Prop :=
  d.card = 2 ∧ ∃ i a j b, (i, a, -1) ∈ d ∧ (j, b, 1) ∈ d ∧ a < b ∧
    M = threshold ((a + b) / 2)

def protocol : Protocol ℕ ℝ (StateClassifier ℝ Unit) :=
  O.feedbackProtocol () 1 (fun x ↦ 0 ≤ x) partition midpointFit (1 / 3) (by norm_num)

theorem first_split : first.Split {0, 1} {2} ∧ protocol.unbiased first {0, 1} {2} := by
  change first.Split {0, 1} {2} ∧ partition first {0, 1} {2}
  norm_num [Batch.Split, partition, first, Finset.subset_iff]

/-- Uniqueness is for the specified training observations. -/
theorem first_fit_iff (M : StateClassifier ℝ Unit) :
    protocol.fit (first.observations {0, 1}) M ↔ M = C := by
  change midpointFit _ M ↔ _
  norm_num [midpointFit, Batch.observations, first, C]

theorem first_fit : protocol.fit (first.observations {0, 1}) C :=
  (first_fit_iff _).mpr rfl

theorem first_accuracy : first.HasAccuracy {2} (protocol.score C) 1 := by
  change first.HasAccuracy {2} (fun x ↦ x - 1) 1
  norm_num [Batch.HasAccuracy, Batch.correct, first, Finset.subset_iff,
    Finset.filter_singleton]

private theorem base_checked (x : ℝ) (ℓ : ℤ) (hx : 0 ≤ x)
    (h : (ℓ = 1 ∧ 1 ≤ x) ∨ (ℓ = -1 ∧ ¬ 1 ≤ x)) :
    Checked protocol.safe protocol.score protocol.label none x ℓ 1 := by
  refine ⟨admitted_none.mpr hx, h.imp And.left And.left, Nat.zero_lt_one, ?_⟩
  change O.feedbackLabel () 1 none x ℓ 1
  apply Online.feedbackLabel_one_iff.mpr
  exact ⟨rfl, h.imp (fun p ↦ ⟨p.1, (base_iff _).mpr p.2⟩)
    (fun p ↦ ⟨p.1, (base_iff _).not.mpr p.2⟩)⟩

theorem first_recorded : protocol.Recorded none first := by
  refine ⟨fun _ hi _ ↦ hi, fun i hi ↦ ⟨hi, ?_⟩⟩
  simp only [first, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;>
    apply base_checked <;> norm_num [first]

private theorem aug_checked (x : ℝ) (hx : 2 ≤ x) :
    Checked protocol.safe protocol.score protocol.label (some C) x 1 1 := by
  refine ⟨admitted_some.mpr ?_, .inl rfl, Nat.zero_lt_one, ?_⟩
  · change 0 ≤ x ∧ 0 ≤ x - 1
    have h : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
    exact ⟨zero_le_one.trans h, sub_nonneg.mpr h⟩
  · change O.feedbackLabel () 1 (some C) x 1 1
    exact Online.feedbackLabel_one_iff.mpr ⟨rfl, .inl ⟨rfl, (aug_iff x).mpr hx⟩⟩

theorem second_recorded : protocol.Recorded (some C) second := by
  constructor
  · intro i hi h
    simp only [second, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · have hn : (0 : ℝ) ≤ 0 - 1 := (admitted_some.mp h).2
      norm_num at hn
    · simp [second]
    · simp [second]
  · intro i hi
    simp only [second, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨by simp [second], aug_checked 2 le_rfl⟩
    · exact ⟨by simp [second], aug_checked 3 (by norm_num)⟩

theorem first_counts : first.failures = {0} ∧ first.calls = 3 := by decide

theorem second_counts : second.failures = ∅ ∧ second.calls = 2 := by decide

theorem first_rate : first.HasRate (1 / 3) := by
  rw [Batch.HasRate, first_counts.1, first_counts.2]
  norm_num

theorem second_rate : second.HasRate 0 := by
  rw [Batch.HasRate, second_counts.1, second_counts.2]
  norm_num

/-- Equality with the threshold does not stop the loop. -/
theorem first_no_stop : ¬ first.Stops protocol.ε := by
  rintro ⟨r, hr, hlt⟩
  exact (first_rate.2.symm.trans hr.2).not_gt hlt

theorem second_stop : second.Stops protocol.ε :=
  ⟨0, second_rate, protocol.positive⟩

theorem first_round : protocol.Round none first (some C) :=
  ⟨first_recorded, ⟨0, by simp [first]⟩, fun _ ↦
    ⟨{0, 1}, {2}, C, first_split.1, first_split.2, first_fit, rfl⟩⟩

theorem second_round : protocol.Round (some C) second none :=
  ⟨second_recorded, ⟨4, by simp [second]⟩, fun hn ↦ (hn second_stop).elim⟩

def models (n : ℕ) : Option (StateClassifier ℝ Unit) :=
  if n = 1 then some C else none

def data (n : ℕ) : Batch ℕ ℝ := if n = 0 then first else second

theorem run : protocol.Run models data 1 := by
  refine ⟨rfl, ?_, ?_, second_stop⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact first_round
    · exact second_round
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    exact first_no_stop

end
end FeedbackRounds
