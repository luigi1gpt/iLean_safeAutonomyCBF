module

import Examples.RobotDisks
import ILeanSafeAutonomyCBF.Learning.StoppingRate
import all Tests.Counterexamples.RobotStopping
import Mathlib.Tactic.NormNum

/-! # Counterexample 104. Premature stopping on the two actual robot replays

Both disk rows enter a single QP. The depth counts calls, including the
infeasible last one. Each identifier represents one retained draw, even
when all draws start at the same state. The threshold is a test choice.
-/

open SafeAutonomyCBF.Learning SafeAutonomyCBF.Learning.Feedback
open Examples.RobotDisks RobotStoppingCounterexample

namespace StoppingRateCounterexample

noncomputable section

abbrev Model := StateClassifier State Bool

def score (C : Model) (x : State) := min (C.H false x) (C.H true x)

/-- Keep the physical and high-order screens and both disks. The fit and
split predicates do not affect a round which stops before training. -/
def protocol (H : ℕ) : Protocol ℕ State Model where
  safe x := Safe x ∧ ({ O with initial := x } : Online Unit State Input Bool).InitialOK ()
  score := score
  label := O.feedbackLabel () H
  unbiased _ train test := train.card = test.card
  fit obs C := ∀ a ∈ obs, 0 ≤ score C a.2.1 ↔ a.2.2 = 1
  ε := 1 / 50
  positive := by norm_num

def batch (H : ℕ) (x : State) (ids : Finset ℕ) : Batch ℕ State where
  pool := ids
  rows := ids
  state := fun _ ↦ x
  sign := fun _ ↦ -1
  queries := fun _ ↦ H

def model (_ : ℕ) : Option Model := none

/-- All attempted draws are retained and all fail on their last call. -/
structure Premature (H : ℕ) (x : State) (ids : Finset ℕ) : Prop where
  recorded : (protocol H).Recorded none (batch H x ids)
  depth : (batch H x ids).AtDepth H
  all_fail : (batch H x ids).failures = ids
  calls : (batch H x ids).calls = ids.card * H
  rate : (batch H x ids).HasRate (1 / H)
  below : (1 : ℝ) / H < 1 / 50
  sample : (batch H x ids).HasSampleRate 1
  sharp : (1 : ℝ) = H * (1 / (H : ℝ))
  stops : (batch H x ids).Stops (1 / 50)
  misses_target : ¬ ∃ f, (batch H x ids).HasSampleRate f ∧ f < 1 / 50
  corrected : ¬ (batch H x ids).Stops ((1 / 50) / H)
  run : (protocol H).Run model (fun _ ↦ batch H x ids) 0
  no_model : ¬ ∃ C, model 0 = some C

/-- The phenomenon persists for any nonempty batch size, without a
distributional claim about how often these repeated states are drawn. -/
theorem repeated {H : ℕ} {x : State} {ids : Finset ℕ} (hi : ids.Nonempty)
    (hH : 50 < H) (hs : Safe x)
    (h₀ : ({ O with initial := x } : Online Unit State Input Bool).InitialOK ())
    (hr : O.feedbackLabel () H none x (-1) H) : Premature H x ids := by
  have hp := (Online.feedbackLabel_calls hr).1
  have hn := Finset.card_pos.mpr hi
  have hN : (0 : ℝ) < ids.card := Nat.cast_pos.mpr hn
  have hD : (0 : ℝ) < H := Nat.cast_pos.mpr hp
  have record : (protocol H).Recorded none (batch H x ids) :=
    ⟨fun _ h _ ↦ h, fun _ h ↦
      ⟨h, admitted_none.mpr ⟨hs, h₀⟩, .inr rfl, hp, hr⟩⟩
  have hd : (batch H x ids).AtDepth H :=
    Batch.atDepth_of_feedbackLabel (O := O) (θ := ()) (old := none) hp (fun _ _ ↦ hr)
  have hf : (batch H x ids).failures = ids := by simp [Batch.failures, batch]
  have hc : (batch H x ids).calls = ids.card * H := by simp [Batch.calls, batch]
  have rate : (batch H x ids).HasRate (1 / H) := by
    unfold Batch.HasRate
    rw [hf, hc]
    refine ⟨Nat.mul_pos hn hp, ?_⟩
    rw [Nat.cast_mul, div_eq_div_iff (mul_pos hN hD).ne' hD.ne', one_mul]
  have small : (1 : ℝ) / H < 1 / 50 :=
    one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast hH)
  have sample : (batch H x ids).HasSampleRate 1 := by
    refine ⟨hn, ?_⟩
    rw [hf]
    exact div_self hN.ne'
  have stop : (batch H x ids).Stops (protocol H).ε := ⟨_, rate, small⟩
  have round : (protocol H).Round none (batch H x ids) none :=
    ⟨record, hi, fun h ↦ (h stop).elim⟩
  have miss : ¬ ∃ f, (batch H x ids).HasSampleRate f ∧ f < 1 / 50 := by
    rintro ⟨f, h, hlt⟩
    rw [← h.2, sample.2] at hlt
    norm_num at hlt
  exact ⟨record, hd, hf, hc, rate, small, sample,
    (hd.full_eq_iff rate sample).mpr (fun _ _ ↦ rfl), stop, miss,
    fun h ↦ (by norm_num : ¬ (1 : ℝ) < 1 / 50) (hd.sample_lt_of_stops sample h),
    ⟨rfl, fun _ _ ↦ round, fun _ h ↦ (Nat.not_lt_zero _ h).elim, stop⟩,
    by simp [model]⟩

/-- Counts for the singleton batch used in both instances below. -/
theorem single_counts (H : ℕ) (x : State) :
    let b := batch H x {0}
    b.pool.card = 1 ∧ (b.pool \ b.rows).card = 0 ∧ b.rows.card = 1 ∧
      b.failures.card = 1 ∧ b.calls = H := by
  simp [batch, Batch.failures, Batch.calls]

theorem depth61 : Premature 61 initial {0} :=
  repeated (Finset.singleton_nonempty _) (by decide) safe_initial screened_initial negative61

theorem depth60 : Premature 60 shifted {0} :=
  repeated (Finset.singleton_nonempty _) (by decide) safe_shifted screened_shifted negative60

end
end StoppingRateCounterexample
