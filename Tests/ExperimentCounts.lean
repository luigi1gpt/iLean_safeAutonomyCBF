module

import ILeanSafeAutonomyCBF.Learning.StoppingRate
import all Tests.RobotDiskTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Table 5.3 under an explicit retained-sample interpretation

Assume the Test entry counts retained rows, the common depth is 60 and
the displayed rate is exact.  The synthetic batches below witness only
call accounting.  They do not reconstruct states, QP solutions or logs.
-/

open SafeAutonomyCBF.Learning.Feedback RobotDiskTable

namespace ExperimentCounts

noncomputable section

/-- The denominator is the total number of calls, not the row count. -/
theorem exact_rate_iff {F Q : ℕ} (hq : 0 < Q) :
    (F : ℝ) / Q = test.rate ↔ Q = 2500 * F := by
  rw [div_eq_iff (Nat.cast_pos.mpr hq).ne']
  have hr : test.rate = 1 / 2500 := by norm_num [test]
  rw [hr]
  have aux : (F : ℝ) = 1 / 2500 * Q ↔ (Q : ℝ) = 2500 * F := by
    constructor <;> intro h <;> linarith
  rw [aux]
  norm_cast

/-- Exact integer projection of the two aggregate inequalities. -/
theorem aggregate_iff (F Q : ℕ) :
    (0 < Q ∧ (F : ℝ) / Q = test.rate ∧
      60 * test.test ≤ Q + 59 * F ∧ Q ≤ 60 * test.test) ↔
      Q = 2500 * F ∧ 2345 ≤ F ∧ F ≤ 2400 := by
  have hn : test.test = 100000 := rfl
  rw [hn]
  constructor
  · rintro ⟨hq, hr, hl, hu⟩
    have he := (exact_rate_iff hq).mp hr
    exact ⟨he, by omega, by omega⟩
  · rintro ⟨he, hl, hu⟩
    have hq : 0 < Q := by omega
    exact ⟨hq, (exact_rate_iff hq).mpr he, by omega, by omega⟩

variable {I X : Type*} {b : Batch I X}

theorem calls_eq (hr : b.HasRate test.rate) :
    b.calls = 2500 * b.failures.card :=
  (exact_rate_iff hr.1).mp hr.2

/-- The Test field is assumed to be the retained count, excluding rejected
draws. No separate assumption on the total call count is made. -/
theorem failure_bounds (hn : b.rows.card = test.test) (hd : b.AtDepth 60)
    (hr : b.HasRate test.rate) : 2345 ≤ b.failures.card ∧ b.failures.card ≤ 2400 := by
  have hc := hd.call_bounds
  rw [hn] at hc
  exact ((aggregate_iff b.failures.card b.calls).mp ⟨hr.1, hr.2, hc⟩).2

/-- Distribute S saved calls over F failed rows, saving at most 59 on
each. After the savings run out, even the remaining failures use 60 calls. -/
def tally (N F S : ℕ) : Batch ℕ Unit where
  pool := Finset.range N
  rows := Finset.range N
  state _ := ()
  sign i := if i < F then -1 else 1
  queries i := 60 - ((S - 59 * i) - (S - 59 * (i + 1)))

/-- A symbolic telescoping sum avoids enumerating the rows. -/
private theorem tally_sum (N S : ℕ) :
    (∑ i ∈ Finset.range N, (60 - ((S - 59 * i) - (S - 59 * (i + 1))))) + S =
      60 * N + (S - 59 * N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    omega

theorem tally_spec {N F S : ℕ} (hf : F ≤ N) (hs : S ≤ 59 * F) :
    (tally N F S).rows.card = N ∧ (tally N F S).failures.card = F ∧
    (tally N F S).AtDepth 60 ∧ (tally N F S).calls + S = 60 * N := by
  have he : (tally N F S).failures = Finset.range F := by
    ext i
    simp [Batch.failures, tally]
    omega
  rw [he, Finset.card_range]
  refine ⟨Finset.card_range N, rfl, ⟨by decide, ?_⟩, ?_⟩
  · intro i _
    simp only [tally]
    split <;> omega
  · have ht := tally_sum N S
    rw [Nat.sub_eq_zero_of_le (show S ≤ 59 * N by omega), Nat.add_zero] at ht
    exact ht

/-- Compatibility at the level of retained identifiers, signs and counts.
This does not assert that a particular feedback problem realizes the data. -/
def Compatible (F Q : ℕ) : Prop :=
  ∃ a : Batch ℕ Unit, a.rows.card = test.test ∧ a.AtDepth 60 ∧
    a.HasRate test.rate ∧ a.failures.card = F ∧ a.calls = Q

/-- Every integer in the interval, with its prescribed call count, is
realizable by a synthetic batch under precisely these counting conditions. -/
theorem attainable_iff (F Q : ℕ) :
    Compatible F Q ↔ Q = 2500 * F ∧ 2345 ≤ F ∧ F ≤ 2400 := by
  constructor
  · rintro ⟨a, hn, hd, hr, rfl, rfl⟩
    exact ⟨calls_eq hr, failure_bounds hn hd hr⟩
  · intro h
    obtain ⟨hq, hr, hl, hu⟩ := (aggregate_iff F Q).mpr h
    have hn : F ≤ test.test := by
      change F ≤ 100000
      omega
    let S := 60 * test.test - Q
    have hs : S ≤ 59 * F := by unfold S; omega
    obtain ⟨hrows, hfail, hd, hcalls⟩ := tally_spec hn hs
    have he : (tally test.test F S).calls = Q := by unfold S at *; omega
    refine ⟨tally test.test F S, hrows, hd, ?_, hfail, he⟩
    rw [Batch.HasRate, he, hfail]
    exact ⟨hq, hr⟩

theorem endpoint_batches : Compatible 2345 5862500 ∧ Compatible 2400 6000000 := by
  rw [attainable_iff, attainable_iff]
  omega

end
end ExperimentCounts
