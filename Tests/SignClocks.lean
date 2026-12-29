module

import all Tests.SignPlant
import all Tests.Counterexamples.RestartSign
import ILeanSafeAutonomyCBF.EventDriven.SignSafety
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Every global first event on two unbounded executions of example 164.
Both start with the original sign rule. The protected clock has an extra
edge at time two, which also recentres the displacement monitor. -/

open Set SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open Counterexamples.RestartSign

namespace SignClockTests

noncomputable section

def tick (band : Bool) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => (if band then 2 else 3) + 2 * n

def clock (band : Bool) : Schedule where
  tick := tick band
  strict := by
    apply strictMono_nat_of_lt_succ
    rintro (_ | _ | n)
    · exact zero_lt_one
    · cases band <;> norm_num [tick]
    · simp only [tick, Nat.cast_add, Nat.cast_one]
      linarith

abbrev J := Unit × Bool

def keep (n : ℕ) : Set J := {ij | n = 0 ∨ ij.2 = true}
def sel (n : ℕ) := watchCols (keep n) (fun ij ↦ col ij.2)
def banded (a : ℝ) (ij : J) := SignBand.signal 1 (col ij.2) a
def peers (a : ℝ) (_ : Unit) := neighbor a

theorem growth (a b : ℝ) (j : Bool) (t : ℝ) (ht : t ∈ Icc a b) :
    |col j t - col j a| ≤ 1 * (t - a) := by
  cases j
  · rw [(columns t).1, (columns a).1, sub_sub_sub_cancel_right,
      abs_of_nonneg (sub_nonneg.mpr ht.1), one_mul]
  · simpa [(columns t).2, (columns a).2] using ht.1

theorem selected_dwell (n : ℕ) :
    ColumnDwell (sel n) (tick false n) (tick false (n + 1)) 1 1 := by
  refine ⟨fun j ↦ (continuous_column j.val.2).continuousOn, ?_,
    fun j ↦ growth _ _ j.val.2⟩
  rintro ⟨⟨_, j⟩, hj⟩
  change 1 ≤ |col j (tick false n)|
  rcases (show n = 0 ∨ j = true from hj) with rfl | rfl
  · exact initial_dwell.margin j
  · rw [(columns _).2, abs_one]

theorem band_gap (n : ℕ) (j : Bool) (h : |col j (tick true n)| < 1) :
    1 ≤ 1 - |col j (tick true n)| := by
  cases j
  · rw [(columns _).1] at h ⊢
    rcases n with _ | _ | n
    · norm_num [tick] at h
    · norm_num [tick]
    · have hl := (abs_lt.mp h).2
      simp only [tick, ite_true] at hl
      linarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [(columns _).2, abs_one] at h
    exact (lt_irrefl _ h).elim

theorem first_face {K : Type} (a : ℝ) {c : K → ℝ → ℝ}
    (hn : ∀ t > a, ¬ switches c a t) :
    FirstAfter (seven (ego a) (peers a) c a) a (a + 2) := by
  have h := first_six a
  refine ⟨h.1, h.2.1.elim (fun e ↦ .inr (.inl e)) (fun e ↦ .inl ⟨(), e⟩), ?_⟩
  rintro t ht (⟨_, e⟩ | e | e)
  · exact h.2.2 t ht (.inr e)
  · exact h.2.2 t ht (.inl e)
  · exact hn t ht.1 e

theorem first_sel (n : ℕ) :
    FirstAfter (seven (ego (tick false n)) (peers (tick false n))
      (sel n) (tick false n)) (tick false n) (tick false (n + 1)) := by
  cases n with
  | zero =>
    refine ⟨zero_lt_one, .inr (.inr ?_), ?_⟩
    · obtain ⟨j, hj⟩ := first_switch.2.1
      exact ⟨⟨((), j), .inl rfl⟩, hj⟩
    rintro t ht (⟨i, e⟩ | e | ⟨j, e⟩)
    · exact first_seven.2.2 t ht (.inl ⟨i, e⟩)
    · exact first_seven.2.2 t ht (.inr (.inl e))
    · exact first_switch.2.2 t ht ⟨j.val.2, e⟩
  | succ n =>
    rw [show tick false (n + 1 + 1) = tick false (n + 1) + 2 by
      cases n <;> norm_num [tick]; ring]
    apply first_face
    rintro t _ ⟨⟨⟨_, j⟩, hj⟩, h⟩
    have he := (show n + 1 = 0 ∨ j = true from hj).resolve_left (Nat.succ_ne_zero n)
    subst j
    apply h
    change Real.sign (col true t) = Real.sign (col true (tick false (n + 1)))
    rw [(columns t).2, (columns _).2]

theorem first_band (n : ℕ) :
    FirstAfter (seven (ego (tick true n)) (peers (tick true n))
      (banded (tick true n)) (tick true n)) (tick true n) (tick true (n + 1)) := by
  rcases n with _ | _ | n
  · have he (ij : J) : banded 0 ij = col ij.2 :=
      funext fun _ ↦ ite_eq_left (initial_dwell.margin ij.2)
    change FirstAfter (seven (ego 0) (peers 0) (banded 0) 0) 0 1
    have eq : seven (ego 0) (peers 0) (banded 0) 0 = events 0 := by
      funext t
      simp [events, seven, race, switches, he, peers, Prod.exists]
    rw [eq]
    exact first_seven
  · rw [show tick true (0 + 1 + 1) = 2 by norm_num [tick]]
    change FirstAfter (seven (ego 1) (peers 1) (banded 1) 1) 1 2
    have edge : FirstAfter (SignEvent.Changed (banded 1 ((), false)) 1) 1 2 := by
      apply (SignBand.first_edge (c := col false) (η := 1) (a := 1)
        (by rw [at_zero, abs_zero]; exact zero_lt_one)
        (continuous_column false).continuousOn).mpr
      refine ⟨one_lt_two, by norm_num [(columns 2).1], ?_⟩
      intro t ht
      change |col false t| ≠ 1
      rw [(columns t).1, abs_of_pos (sub_pos.mpr ht.1)]
      exact ne_of_lt (by linarith [ht.2])
    refine ⟨one_lt_two, .inr (.inr ⟨((), false), edge.2.1⟩), ?_⟩
    intro t ht
    obtain ⟨he, hn⟩ := inside (a := 1) (t := t) ⟨ht.1.le, by linarith [ht.2]⟩
    rintro (⟨_, h⟩ | h | ⟨⟨_, _ | _⟩, h⟩)
    · exact hn.not_hit h
    · exact he.not_hit h
    · exact edge.2.2 t ht h
    · exact h (by simp [banded, SignBand.signal, (columns t).2, (columns 1).2])
  · rw [show tick true (n + 2 + 1) = tick true (n + 2) + 2 by
      simp only [tick, Nat.cast_add, Nat.cast_one]; ring]
    have ha : 2 ≤ tick true (n + 2) := by
      simp only [tick, ite_true]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    apply first_face
    rintro t ht ⟨⟨_, j⟩, h⟩
    have pos (s : ℝ) (hs : 2 ≤ s) : 1 ≤ col j s := by
      cases j
      · rw [(columns s).1]; linarith
      · exact (columns s).2.ge
    have arm : 1 ≤ |col j (tick true (n + 2))| := (pos _ ha).trans (le_abs_self _)
    exact h (by simp only [banded, SignBand.signal, ite_eq_left arm,
      Real.sign_of_pos (zero_lt_one.trans_le (pos _ ha)),
      Real.sign_of_pos (zero_lt_one.trans_le (pos _ (ha.trans ht.le)))])

end

end SignClockTests
