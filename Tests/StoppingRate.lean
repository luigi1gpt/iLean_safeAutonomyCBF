module

import ILeanSafeAutonomyCBF
import all Tests.FeedbackTraining
import Mathlib.Tactic.NormNum

/-! # Denominator, equality and first-stop regressions for Figure 5.5 -/

open SafeAutonomyCBF.Learning.Feedback FeedbackTrainingChecks

namespace StoppingRateTests

noncomputable section

theorem depth : b.AtDepth 2 := by
  constructor <;> norm_num [b]

theorem rates : b.HasRate (1 / 3) ∧ b.HasSampleRate (1 / 2) := by
  norm_num [Batch.HasRate, Batch.HasSampleRate, b, Batch.calls, Batch.failures,
    Finset.filter_insert, Finset.filter_singleton]

/-- Four draws, two different screening reasons and only two labelled rows. -/
theorem report :
    b.report 2 = some ⟨4, 2, 2, 1, 3, 2, 1 / 3, 1 / 2⟩ ∧
    (2 : ℕ) ∈ b.pool \ b.rows ∧ (3 : ℕ) ∈ b.pool \ b.rows := by
  have hr := logged.report_spec (by simp [b]) depth
  obtain ⟨s, hs, hd, _, hn, hp, hF, hQ, hH, hc, hf⟩ := hr
  have he : s.perCall = 1 / 3 := hc.2.symm.trans rates.1.2
  have he' : s.perSample = 1 / 2 := hf.2.symm.trans rates.2.2
  refine ⟨?_, (logged.rejected_iff).mpr ?_, (logged.rejected_iff).mpr ?_⟩
  · rw [hs]
    norm_num [b, Batch.calls, Batch.failures, Finset.filter_insert, Finset.filter_singleton]
      at hd hn hF hQ
    have hrej : s.rejected = 2 := by omega
    cases s
    simp_all
  · norm_num [P, b, current]
  · norm_num [P, b, current]

/-- Scaling by the common depth can reject a batch meeting the actual target. -/
theorem conservative :
    b.Stops ((3 / 5) * b.rows.card / b.calls) ∧ ¬ b.Stops ((3 / 5) / 2) := by
  refine ⟨(Batch.stops_rescaled_iff rates.2 rates.1.1).mpr (by norm_num), ?_⟩
  rintro ⟨r, hr, hlt⟩
  rw [← hr.2, rates.1.2] at hlt
  norm_num at hlt

def late : Batch ℕ ℕ := { b with queries := fun _ ↦ 2 }

/-- At the exact cut the strict stopping test must continue. -/
theorem equality :
    late.HasRate (1 / 4) ∧ late.HasSampleRate (1 / 2) ∧
    ¬ late.Stops ((1 / 2) / 2) ∧ ¬ late.Stops ((1 / 2) * late.rows.card / late.calls) := by
  norm_num [Batch.HasRate, Batch.HasSampleRate, Batch.stops_iff, late, b, Batch.calls,
    Batch.failures, Finset.filter_insert, Finset.filter_singleton]

def fast : Batch Unit Unit := ⟨{()}, {()}, id, fun _ ↦ -1, fun _ ↦ 1⟩

/-- When all fail at once, the capped upper bound is sharp even though
the raw upper bound is strict. The same counts are valid at depth one. -/
theorem capped :
    fast.AtDepth 1 ∧ fast.HasRate 1 ∧ fast.HasSampleRate 1 ∧
    (1 : ℝ) = min 1 (3 * 1) ∧ (1 : ℝ) < 3 * 1 := by
  have ha (n : ℕ) (hn : 0 < n) : fast.AtDepth n := by
    refine ⟨hn, fun _ _ ↦ ⟨Nat.zero_lt_one, hn, ?_⟩⟩
    simp [fast]
  have hr : fast.HasRate 1 := by
    norm_num [fast, Batch.HasRate, Batch.failures, Batch.calls]
  have hf : fast.HasSampleRate 1 := by
    norm_num [fast, Batch.HasSampleRate, Batch.failures]
  refine ⟨ha 1 (by decide), hr, hf, ?_, by norm_num⟩
  have hc := (ha 1 (by decide)).calls_eq_rows_iff.mpr (fun _ _ ↦ rfl)
  have agreement := (Batch.rates_eq_iff hr hf).mpr (.inr hc)
  have he := ((ha 3 (by decide)).upper_eq_iff hr hf).mpr (.inl (by simp [fast, Batch.failures]))
  simpa only [Nat.cast_ofNat] using agreement.trans he

theorem empty :
    (∀ f, ¬ ({ b with rows := ∅ } : Batch ℕ ℕ).HasSampleRate f) ∧
    ({ b with rows := ∅ } : Batch ℕ ℕ).report 2 = none ∧
    ¬ b.AtDepth 0 ∧ b.report 0 = none ∧
    ¬ ({ b with queries := fun _ ↦ 1 } : Batch ℕ ℕ).AtDepth 2 := by
  refine ⟨by simp [Batch.HasSampleRate], by simp [Batch.report],
    fun h ↦ (lt_irrefl 0) h.pos, by simp [Batch.report], ?_⟩
  intro h
  have he := (h.costs 0 (by simp [b])).2.2 (by simp [b])
  contradiction

/-- An abstract two-round protocol exercises the nonterminal update.
The second solver accepts both rows, with no change of the retained pool. -/
def train : Protocol ℕ ℕ Unit where
  safe _ := True
  score _ _ := 0
  label old x ℓ q := if old = none ∧ x = 1 then ℓ = -1 ∧ q = 1 else ℓ = 1 ∧ q = 2
  unbiased _ tr te := tr.card = te.card
  fit obs _ := ∀ z ∈ obs, z.2.2 = 1
  ε := 1 / 10
  positive := by norm_num

def raw : Batch ℕ ℕ := { b with pool := {0, 1} }
def done : Batch ℕ ℕ := { raw with sign := fun _ ↦ 1, queries := fun _ ↦ 2 }
def models (i : ℕ) : Option Unit := if i = 1 then some () else none
def data (i : ℕ) : Batch ℕ ℕ := if i = 0 then raw else done

theorem trained : train.Run models data 1 := by
  have hr : train.Recorded none raw := by
    constructor <;> norm_num [train, Checked, raw, b]
  have hd : train.Recorded (some ()) done := by
    constructor <;> norm_num [train, Checked, done, raw, b]
  have hs : done.Stops train.ε := by
    norm_num [train, done, raw, b, Batch.stops_iff, Batch.calls, Batch.failures]
  have hn : ¬ raw.Stops train.ε := by
    norm_num [train, raw, b, Batch.stops_iff, Batch.calls, Batch.failures,
      Finset.filter_insert, Finset.filter_singleton]
  refine ⟨rfl, ?_, ?_, hs⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · refine ⟨hr, by simp [data, raw, b], fun _ ↦ ⟨{0}, {1}, (), ?_, rfl, ?_, rfl⟩⟩
      · simp [Batch.Split, data, raw, b]
      · simp [train, data, Batch.observations, raw, b]
    · exact ⟨hd, by simp [data, done, raw, b], fun h ↦ (h hs).elim⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact hn

theorem usable :
    (∃ C, models 1 = some C) ∧ ∃ f, (data 1).HasSampleRate f ∧ f < 1 / 5 := by
  have hd : (data 1).AtDepth 2 := by constructor <;> norm_num [data, done]
  exact trained.model_and_sample (by decide) hd (by norm_num [train])

end
end StoppingRateTests
