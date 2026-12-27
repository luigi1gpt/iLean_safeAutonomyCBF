module

import ILeanSafeAutonomyCBF.EventDriven.HighTrigger
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A first contact caused only by the highest derivative

Use the error t³ and the model at rest. Derivatives are computed on each
closed segment, including both endpoints, from the actual pair of traces.
-/

open Set SafeAutonomyCBF.EventDriven

namespace HighTriggerTests

noncomputable section

def x (t : ℝ) := t ^ 3
def y (_ : ℝ) := (0 : ℝ)
def c (_ : Unit) := ContinuousLinearMap.id ℝ ℝ

def trace (m : ℕ) (b : ℝ) : HighMonitor Unit m :=
  highObserve c x y (Icc 0 b) 0 (fun _ ↦ 2) (fun _ _ ↦ 6) (fun _ ↦ 1)

theorem error_eq : stateError x y = (· ^ 3) := by
  funext t
  simp [stateError, x, y]

theorem regular {b : ℝ} (hb : 0 < b) : (trace 2 b).Regular (Icc 0 b) := by
  apply regular_highObserve (y := y) continuousOn_const _ (uniqueDiffOn_Icc hb)
  rw [error_eq]
  fun_prop

theorem derivatives {b t : ℝ} (hb : 0 < b) (ht : t ∈ Icc 0 b) (m : ℕ) :
    (trace m b).de 1 t () = 3 * t ^ 2 ∧ (trace m b).de 2 t () = 6 * t := by
  change iteratedDerivWithin 1 (stateError x y) (Icc 0 b) t = _ ∧
    iteratedDerivWithin 2 (stateError x y) (Icc 0 b) t = _
  rw [error_eq, iteratedDerivWithin_pow ht (uniqueDiffOn_Icc hb),
    iteratedDerivWithin_pow ht (uniqueDiffOn_Icc hb)]
  norm_num [Nat.descFactorial]

theorem lower_inside {b t : ℝ} (hb : 0 < b) (ht : t ∈ Icc 0 b) (ht1 : t ≤ 1) :
    (trace 1 b).Inside t := by
  refine ⟨?_, ?_, ?_⟩
  · intro _
    change |t ^ 3 - 0| < (2 : ℝ)
    rw [sub_zero, abs_of_nonneg (pow_nonneg ht.1 _)]
    exact (pow_le_one₀ ht.1 ht1).trans_lt (by norm_num)
  · intro k hk hm i
    obtain rfl : k = 1 := by omega
    rw [(derivatives hb ht 1).1, abs_of_nonneg (by positivity)]
    change 3 * t ^ 2 < 6
    linarith [pow_le_one₀ ht.1 ht1 (n := 2)]
  · intro _
    change |(0 : ℝ) - 0| < 1
    norm_num

theorem before {b t : ℝ} (hb : 0 < b) (ht : t ∈ Icc 0 b) (ht1 : t < 1) :
    (trace 2 b).Inside t := by
  have hlo := lower_inside hb ht ht1.le
  refine ⟨hlo.1, ?_, hlo.2.2⟩
  intro k hk hm i
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact hlo.2.1 1 le_rfl le_rfl i
  · rw [(derivatives hb ht 2).2, abs_of_nonneg (mul_nonneg (by norm_num) ht.1)]
    change 6 * t < 6
    linarith

/-- Dropping order two misses the event at the right endpoint. -/
theorem highest_only :
    (trace 1 1).Inside 1 ∧ ¬ (trace 1 1).Hit 1 ∧ FirstAfter (trace 2 1).Hit 0 1 := by
  have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hlo := lower_inside zero_lt_one ht le_rfl
  refine ⟨hlo, hlo.not_hit, zero_lt_one, .inr (.inl ⟨2, by decide, le_rfl, (), ?_⟩), ?_⟩
  · rw [(derivatives zero_lt_one ht 2).2, mul_one, abs_of_pos (by norm_num)]
    rfl
  · intro t h
    exact (before zero_lt_one ⟨h.1.le, h.2.le⟩ h.2).not_hit

theorem first_bounds :
    (∀ q ∈ Ico (0 : ℝ) 1, (trace 2 1).Inside q) ∧
    (∀ q ∈ Icc (0 : ℝ) 1, (trace 2 1).Within q) :=
  HighMonitor.bounds_until_first (regular zero_lt_one)
    (before zero_lt_one ⟨le_rfl, zero_le_one⟩ zero_lt_one) highest_only.2.2

/-- The shorter hold has its own derivative domain and no terminal event. -/
theorem truncated {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    (trace 2 (1 / 2)).Inside t ∧ (trace 2 (1 / 2)).Within t := by
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hi := HighMonitor.inside_of_no_hit (regular hb)
    (before hb ⟨le_rfl, hb.le⟩ zero_lt_one)
    (fun _ h ↦ (before hb ⟨h.1.le, h.2⟩ (h.2.trans_lt (by norm_num))).not_hit) ht
  exact ⟨hi, hi.within⟩

/-- Coincident traces at rest require no fictitious next event, at any order. -/
def rest (m : ℕ) : HighMonitor Unit m :=
  highObserve c y y (Ici 0) 0 (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1)

theorem forever (m : ℕ) : ∀ t ∈ Ici (0 : ℝ), (rest m).Inside t := by
  have he : stateError y y = 0 := by ext; simp [stateError]
  have hc : (rest m).Regular (Ici 0) := by
    apply regular_highObserve (y := y) continuousOn_const _ (uniqueDiffOn_Ici 0)
    rw [he]
    exact contDiffOn_const
  have ha : (rest m).Inside 0 := by
    norm_num [rest, inside_highObserve_iff, he]
  rcases HighMonitor.first_or_forever hc ha with ⟨b, hb, _⟩ | h
  · have hn : ¬ (rest m).Hit b := by
      norm_num [rest, HighMonitor.Hit, highObserve, he, y, c]
    exact (hn hb.2.1).elim
  · exact h

end

end HighTriggerTests
