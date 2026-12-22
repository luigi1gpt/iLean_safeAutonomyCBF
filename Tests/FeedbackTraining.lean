module

import ILeanSafeAutonomyCBF.Learning.FeedbackTraining
import Mathlib.Tactic.NormNum

/-! # Screening, counting, accuracy and a finite first stop -/

open SafeAutonomyCBF.Learning.Feedback

namespace FeedbackTrainingChecks

noncomputable section

def current (x : ℕ) : ℝ := if x = 0 then 0 else if x = 1 then 1 else -1

def P : Protocol ℕ ℕ (ℕ → ℝ) where
  safe x := x ≠ 3
  score := id
  label _ x ℓ q := (x = 0 ∧ ℓ = 1 ∧ q = 2) ∨ (x = 1 ∧ ℓ = -1 ∧ q = 1)
  unbiased _ u v := u.card = v.card
  fit d H := ∀ a ∈ d, (0 ≤ H a.2.1 ↔ a.2.2 = 1)
  ε := 2 / 5
  positive := by norm_num

def b : Batch ℕ ℕ where
  pool := {0, 1, 2, 3}
  rows := {0, 1}
  state := id
  sign i := if i = 0 then 1 else -1
  queries i := if i = 0 then 2 else 1

example : Admitted P.safe P.score none 2 ∧ ¬ Admitted P.safe P.score none 3 := by
  simp [P]

example : Admitted P.safe P.score (some current) 0 ∧
    ¬ Admitted P.safe P.score (some current) 2 := by
  norm_num [P, current]

theorem logged : P.Recorded (some current) b := by
  constructor <;> norm_num [P, b, Checked, current]

example : 2 ∈ b.pool ∧ 2 ∉ b.rows := by
  rw [logged.mem_iff]
  norm_num [P, b, current]

/-- Three QP calls, one failure. Substituting the row count would reverse the decision. -/
theorem end_now : b.Stops P.ε ∧ P.ε < (b.failures.card : ℝ) / b.rows.card := by
  norm_num [Batch.stops_iff, Batch.calls, Batch.failures, b, P,
    Finset.filter_insert, Finset.filter_singleton]

example : P.Round (some current) b none :=
  ⟨logged, ⟨0, by simp [b]⟩, fun h ↦ (h end_now.1).elim⟩

example : ¬ b.Stops (1 / 3) := by
  rw [Batch.stops_iff_no_failures (by norm_num [Batch.calls, b]) (by norm_num)
    (by norm_num [Batch.calls, b])]
  norm_num [Batch.failures, b]

example : ¬ P.Recorded none b := by
  intro h
  have := h.complete 2 (by simp [b]) (by simp [P, b])
  simp [b] at this

example : ¬ b.Split {0} {0, 1} := by simp [Batch.Split, b]

example : b.Split {0} {1} := by simp [Batch.Split, b]

example : ¬ (b.HasAccuracy ∅ current 0) := fun h ↦ Finset.not_nonempty_empty h.2.1

example (ε : ℝ) : ¬ ({b with rows := ∅} : Batch ℕ ℕ).Stops ε := by
  simp [Batch.stops_iff, Batch.calls]

example : ¬ Checked P.safe P.score P.label none 1 (-1) 0 := by simp [Checked]

def improved (x : ℕ) : ℝ := if x = 0 then 1 else -1

example : b.HasAccuracy b.rows current (1 / 2) ∧ b.HasAccuracy b.rows improved 1 ∧
    b.correct b.rows current ⊆ b.correct b.rows improved := by
  have h : b.correct b.rows current = {0} := by
    rw [show b.rows = {0, 1} from rfl, Batch.correct, Finset.filter_insert, Finset.filter_singleton]
    norm_num [b, current]
  have g : b.correct b.rows improved = {0, 1} := by
    rw [show b.rows = {0, 1} from rfl, Batch.correct, Finset.filter_insert, Finset.filter_singleton]
    norm_num [b, improved]
  unfold Batch.HasAccuracy
  rw [h, g]
  norm_num [b]

example : {x : ℕ | x ∈ b.rows ∧ current x < 0} ⊆ {x | x ∈ b.rows ∧ improved x < 0} := by
  apply shrink_iff.mpr
  norm_num [b, current, improved]

/-- Two replay batches suffice when one failure disappears and the
second round passes. No condition is imposed after the stop. -/
example {I X M : Type*} {Q : Protocol I X M} {m : ℕ → Option M} {d : ℕ → Batch I X}
    (h0 : m 0 = none) (hr : Q.Round (m 0) (d 0) (m 1))
    (hr' : Q.Round (m 1) (d 1) (m 2)) (he : (d 1).Stops Q.ε)
    (hf : (d 1).failures.card < (d 0).failures.card) :
    ∃ n ≤ (d 0).failures.card, Q.Run m d n := by
  apply Protocol.terminates_of_decrease h0
  · intro i h
    have hi : i ≤ 1 := le_of_not_gt fun hlt ↦ h 1 hlt he
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact hr
    · exact hr'
  · intro i h _
    obtain rfl : i = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ h 1 hpos he
    exact hf

end
end FeedbackTrainingChecks
