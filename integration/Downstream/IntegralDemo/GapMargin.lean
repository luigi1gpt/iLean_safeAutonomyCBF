module

import all IntegralDemo.GapMarginPath
import all IntegralDemo.GapMarginDecision
import ILeanSafeAutonomyCBF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Independent client for the ACC recursion with a binding force limit

After k steady holds the reference force rises to four. Apply the
limited optimum on one more interval. The last decision is taken after
synchronizing to the terminal state and updating both offsets.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven
open SafeAutonomyCBF.EventDriven.Gap SafeAutonomyCBF.SampledData

namespace IntegralDemo.GapMargin

noncomputable section

def steadyBudget (a : ℝ) :
    HoldBudget (box 1 (5 + a)) steady a (a + 1 / 20) 3 (1 / 2) 3 where
  L i := match i with
    | .distance => 1
    | _ => 0
  base := 0
  gain := 1 / 20
  gain_nonneg := by norm_num
  accel := by norm_num [steady]
  slack := by norm_num [box]
  rate := by norm_num [steady, box]
  growth i := by cases i <;> norm_num
  change t ht i := by
    cases i <;> simp [Box.signal, box, steady, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  budget i _ := by cases i <;> norm_num [Box.signal, Box.radius, box, steady]
  buffer := by norm_num [box]

def driftBudget (a : ℝ) :
    HoldBudget (box 1 (5 + a)) (drift a) a (a + 1 / 20) 3 (1 / 2) (7 / 2) where
  L i := match i with
    | .speed => 1 / 2
    | .distance => 1
    | .error => 1 / 1600
    | .rate => 1 / 40
    | .accel => 0
  base := 0
  gain := 1 / 20
  gain_nonneg := by norm_num
  accel := by norm_num [drift]
  slack := by norm_num [box]
  rate := by norm_num [drift, box]
  growth i := by cases i <;> norm_num
  change t ht i := by
    have hp : 0 ≤ t - a := sub_nonneg.mpr ht.1
    have hu : t - a ≤ 1 / 20 := by linarith [ht.2]
    have hq := mul_le_mul_of_nonneg_left hu hp
    cases i <;> norm_num [Box.signal, box, drift] <;>
      rw [abs_le] <;> constructor <;> nlinarith
  budget i _ := by cases i <;> norm_num [Box.signal, Box.radius, box, drift]
  buffer := by norm_num [box]

def gap (k : ℕ) (t : ℝ) := 5 + t - 19 / 80 * (max 0 (t - clock.tick k)) ^ 2
def rate (k : ℕ) (t : ℝ) := 1 - 19 / 40 * max 0 (t - clock.tick k)

theorem before {k : ℕ} {t : ℝ} (ht : t ≤ clock.tick k) :
    gap k t = 5 + t ∧ rate k t = 1 := by
  simp [gap, rate, max_eq_left (sub_nonpos.mpr ht)]

theorem after {k : ℕ} {t : ℝ} (ht : clock.tick k ≤ t) :
    (drift (clock.tick k) t).gap = gap k t ∧ A.rate (drift (clock.tick k) t) = rate k t := by
  simp [gap, rate, drift, Reading.gap, Gap.Model.rate, A, max_eq_right (sub_nonneg.mpr ht)]
  constructor <;> ring

def Q (k i : ℕ) : Decision :=
  if i ≤ k then stage (clock.tick i) (if i < k then 3 else 4)
  else terminal (clock.tick k)

def old (k i : ℕ) : ℝ := if i ≤ k then 3 else 7 / 2
def radius (k i : ℕ) : ℝ := if i ≤ k then 1 / 2 else 19 / 20
def obs (k i : ℕ) := if i < k then steady else drift (clock.tick k)
def decision (k i : ℕ) : ℝ × ℝ := if i < k then (3, 0) else (7 / 2, 0)

theorem reserve {k i : ℕ} (hi : i ≤ k + 1) :
    (Q k i).WindowReserve (old k i) (radius k i) (gap k (clock.tick i))
      (rate k (clock.tick i)) 0 := by
  by_cases h : i ≤ k
  · obtain ⟨hg, hq⟩ := before (clock.strict.monotone h)
    rw [hg, hq, Q, old, radius, ite_eq_left h, ite_eq_left h, ite_eq_left h]
    exact stage_reserve _ _
  obtain rfl : i = k + 1 := by omega
  obtain ⟨hg, hq⟩ := after (clock.strict k.lt_succ_self).le
  rw [← hg, ← hq, Q, old, radius, ite_eq_right h, ite_eq_right h, ite_eq_right h, period]
  obtain ⟨_, hx, hr, _⟩ := endpoint (clock.tick k)
  rw [hx, hr]
  exact terminal_reserve _

theorem solve {k i : ℕ} (hi : i < k + 1) :
    ((Q k i).limited (old k i) (radius k i)).IsOptimal (decision k i) := by
  have h : i ≤ k := by omega
  simp only [Q, old, radius, decision, ite_eq_left h]
  by_cases h' : i < k
  · simp only [ite_eq_left h']
    exact cruise_opt (tick_nonneg _)
  simp only [ite_eq_right h']
  exact change_opt (tick_nonneg _)

theorem execute (k : ℕ) :
    LimitedExecution clock (Q k) (old k) (radius k) (obs k) (decision k)
      (gap k) (rate k) (k + 1) := by
  constructor
  · exact fun _ hi ↦ ⟨0, reserve hi⟩
  · exact fun _ hi _ ↦ solve hi
  · intro i hi _
    have h : i ≤ k := by omega
    simp only [Q, old, radius, obs, decision, ite_eq_left h, period]
    rcases h.eq_or_lt with h' | h'
    · subst i
      simp only [lt_self_iff_false, ite_false]
      exact ⟨drift_run _ _, ⟨driftBudget _⟩⟩
    simp only [ite_eq_left h']
    exact ⟨steady_run _, ⟨steadyBudget _⟩⟩
  · intro i hi t ht
    have h : i ≤ k := by omega
    simp only [Q, obs, ite_eq_left h]
    rcases h.eq_or_lt with h' | h'
    · subst i
      simp only [lt_self_iff_false, ite_false]
      exact after ht.1
    have hb := before (ht.2.trans (clock.strict.monotone h'))
    rw [hb.1, hb.2, ite_eq_left h']
    norm_num [stage, A, Gap.Model.rate, Reading.gap, steady]
  · intro i _
    by_cases h : i < k <;> simp [old, decision, h]

theorem initial (k : ℕ) :
    0 ≤ gap k (clock.tick 0) ∧ 0 ≤ rate k (clock.tick 0) + gap k (clock.tick 0) := by
  obtain ⟨hg, hq⟩ := before (clock.strict.monotone (Nat.zero_le k))
  rw [hg, hq]
  norm_num [clock, Schedule.periodic]

def restricted (k i : ℕ) := (Q k i).limited (old k i) (radius k i)

theorem final_feasible (k : ℕ) :
    ∃ z, (restricted k (k + 1)).IsOptimal z ∧
      GapReset.Inside ((data v₁).sample v₁
        (GapReset.update 0 (driftSum (sample k) (k + 1))) z.1) (1 / 20) (1 / 20) := by
  have h := (execute k).recursive (initial k).1 (initial k).2
  obtain ⟨z, hz, _⟩ := (h.1 (k + 1) le_rfl).2
  refine ⟨z, hz, terminal_restart k ?_⟩
  simpa only [Q, old, radius, Nat.not_succ_le_self, ite_false] using hz.1

/-- Check the old input against the actual preceding decision. The
monitor sees a nonzero jump in acceleration when the force changes. -/
theorem actual_switch (k : ℕ) :
    (if k = 0 then old k 0 else (decision k (k - 1)).1) = 3 ∧
    (decision k k).1 = 7 / 2 ∧
    (obs k k (clock.tick k)).d = 1 / 40 ∧
    |(decision k k).1 - (if k = 0 then old k 0 else (decision k (k - 1)).1)| ≤ radius k k ∧
    GapReset.Inside ((obs k k (clock.tick k)).r, (obs k k (clock.tick k)).d)
      (Q k k).B.ν (Q k k).B.μ := by
  refine ⟨?_, by simp [decision], by simp [obs, drift],
    (execute k).restarts (initial k).1 (initial k).2 _ k.lt_succ_self⟩
  cases k <;> simp [old, decision]

theorem thirty_seconds :
    (∀ i ≤ 600, (restricted 599 i).IsFeasible ∧ (restricted 599 i).HasUniqueOptimum) ∧
    (∀ i < 600, (restricted 599 i).IsOptimal (decision 599 i)) ∧
    (∀ i < 600, GapReset.Inside ((obs 599 i (clock.tick i)).r, (obs 599 i (clock.tick i)).d)
      (Q 599 i).B.ν (Q 599 i).B.μ) ∧
    ∀ t ∈ Icc (0 : ℝ) 30, 0 ≤ gap 599 t ∧ 0 ≤ rate 599 t + gap 599 t := by
  obtain ⟨hg, hp⟩ := initial 599
  obtain ⟨hf, ho, hs⟩ := (execute 599).recursive hg hp
  refine ⟨hf, ho, fun i hi ↦ ((execute 599).restarts hg hp i hi).2, ?_⟩
  rw [show clock.tick 0 = 0 by simp [clock, Schedule.periodic],
    show clock.tick (599 + 1) = 30 by norm_num [clock, Schedule.periodic]] at hs
  exact hs

end

end IntegralDemo.GapMargin
