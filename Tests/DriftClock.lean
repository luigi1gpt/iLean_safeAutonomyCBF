module

import all Tests.DriftPlant
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Actual contact times of the drift monitors in counterexample 160

A post-reset state on a face cannot start a strictly interior hold.
If one nevertheless searches strictly later times for another equality,
the third hit occurs at four. The corrected model has its own clock.
-/

open Set SafeAutonomyCBF.EventDriven DriftPlant

namespace DriftClock

noncomputable section

/-- The corrected clock competes with the model displacement face. -/
def delay (s : ℝ) := min 1 (10 / (s + 1))

theorem delay_pos {s : ℝ} (hs : 0 ≤ s) : 0 < delay s :=
  lt_min one_pos (div_pos (by norm_num) (by linarith))

theorem restart (s : ℝ) : (mon s s).Inside s := by
  norm_num [Monitor.Inside, Fin.forall_fin_two, e0, e1, de0, de1, shift0, shift1]

/-- The open interval before the earlier of the two candidate times
excludes hits of all six monitored components. -/
theorem corrected_inside {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Ico s (s + delay s)) :
    (mon s s).Inside t := by
  have h₀ := sub_nonneg.mpr ht.1
  have hd : t - s < delay s := by linarith [ht.2]
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hd
  have hm := (lt_div_iff₀ (by linarith : 0 < s + 1)).mp h₂
  simp only [Monitor.Inside, Fin.forall_fin_two, w_eq, v_eq, s_eq, e0, e1, de0, de1,
    shift0, shift1, sub_self, zero_mul, add_zero, abs_zero]
  rw [abs_of_nonneg (div_nonneg (sq_nonneg (t - s)) (by norm_num : (0 : ℝ) ≤ 2)),
    abs_of_nonneg h₀, abs_of_nonneg (mul_nonneg h₀ (by linarith : 0 ≤ s + 1))]
  exact ⟨⟨by nlinarith [mul_lt_mul_of_pos_right h₁ (by linarith : 0 < t - s + 1)],
    by norm_num⟩, ⟨h₁, one_pos⟩, hm, by linarith⟩

theorem corrected {s : ℝ} (hs : 0 ≤ s) :
    FirstAfter (mon s s).Hit s (s + delay s) := by
  refine ⟨lt_add_of_pos_right _ (delay_pos hs), ?_, fun t ht ↦
    (corrected_inside hs ⟨ht.1.le, ht.2⟩).not_hit⟩
  rcases le_total (1 : ℝ) (10 / (s + 1)) with h | h
  · refine Or.inr (Or.inl ⟨0, ?_⟩)
    rw [de0, v_eq, add_sub_cancel_left, delay, min_eq_left h, abs_one]
  · refine Or.inr (Or.inr ⟨0, ?_⟩)
    rw [shift0, s_eq, add_sub_cancel_left, delay, min_eq_right h,
      div_mul_cancel₀ _ (by linarith : s + 1 ≠ 0)]
    norm_num

theorem unit {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 9) :
    FirstAfter (mon s s).Hit s (s + 1) := by
  have h : (1 : ℝ) ≤ 10 / (s + 1) :=
    (le_div_iff₀ (by linarith [hs.1])).mpr (by linarith [hs.2])
  simpa only [delay, min_eq_left h] using corrected hs.1

/-- Two faces are reached simultaneously when the segment begins at nine. -/
theorem simultaneous :
    FirstAfter (mon 9 9).Hit 9 10 ∧
      (mon 9 9).de 10 0 = 1 ∧ (mon 9 9).shift 10 0 = 10 := by
  refine ⟨?_, ?_⟩
  · convert unit (s := 9) (by norm_num) using 1
    norm_num
  · norm_num [de0, shift0]

/-- At ten the displacement reaches its limit before the velocity error reaches one. -/
theorem early :
    FirstAfter (mon 10 10).Hit 10 (10 + 10 / 11) ∧
      (mon 10 10).de (10 + 10 / 11) 0 < 1 ∧ (mon 10 10).shift (10 + 10 / 11) 0 = 10 := by
  rw [show (10 : ℝ) / 11 = delay 10 by norm_num [delay]]
  refine ⟨corrected (by norm_num), ?_⟩
  norm_num [de0, shift0, delay]

/-- The third hold starts on a face but re-enters the interior at all
strictly intermediate times. -/
theorem reentry {t : ℝ} (ht : t ∈ Ioo (2 : ℝ) 4) : (mon 2 3).Inside t := by
  obtain ⟨hl, hu⟩ := ht
  simp only [Monitor.Inside, Fin.forall_fin_two, w_eq, v_eq, s_eq, e0, e1, de0, de1,
    shift0, shift1, abs_lt]
  refine ⟨⟨⟨?_, ?_⟩, by norm_num⟩, ⟨⟨by linarith, by linarith⟩, by norm_num⟩,
    ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · nlinarith [sq_nonneg (t - 3)]
  · nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)]

theorem boundary : (mon 2 3).Within 2 ∧ ¬ (mon 2 3).Inside 2 := by
  norm_num [Monitor.Within, Monitor.Inside, Fin.forall_fin_two, e0, e1, de0, de1,
    shift0, shift1]

theorem outside : ¬ (mon 4 6).Within 4 := by
  intro h
  have he := h.2.1 0
  norm_num [de0] at he

/-- Literal positive-delay searches, including a continuation without
the strict-restart certificate at time two. -/
theorem first_three :
    FirstAfter (mon 0 0).Hit 0 1 ∧ FirstAfter (mon 1 1).Hit 1 2 ∧
    FirstAfter (mon 2 3).Hit 2 4 := by
  refine ⟨?_, ?_, by norm_num, Or.inr (Or.inl ⟨0, ?_⟩), fun _ ht ↦ (reentry ht).not_hit⟩
  · simpa only [zero_add] using unit (s := 0) (by norm_num)
  · simpa only [one_add_one_eq_two] using unit (s := 1) (by norm_num)
  · norm_num [de0]

/-- The explicit weak bounds include both ends of the third hold. -/
theorem third_closed {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 4) : (mon 2 3).Within t := by
  obtain ⟨hl, hu⟩ := ht
  simp only [Monitor.Within, Fin.forall_fin_two, w_eq, v_eq, s_eq, e0, e1, de0, de1,
    shift0, shift1, abs_le]
  refine ⟨⟨⟨?_, ?_⟩, by norm_num⟩, ⟨⟨by linarith, by linarith⟩, by norm_num⟩,
    ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · nlinarith [sq_nonneg (t - 3)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

/-- The displacement and state error have substantial slack on the original clock. -/
theorem margins {s a t : ℝ}
    (h : (a = s ∧ s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc s (s + 1)) ∨
      (s = 2 ∧ a = 3 ∧ t ∈ Icc (2 : ℝ) 4)) :
    (∀ i, |(mon s a).e t i| ≤ 1 / 2) ∧ (∀ i, |(mon s a).shift t i| ≤ 8) := by
  simp only [Fin.forall_fin_two, e0, e1, shift0, shift1, abs_le]
  rcases h with ⟨rfl, ⟨hl, hu⟩, ⟨hl', hu'⟩⟩ | ⟨rfl, rfl, ⟨hl, hu⟩⟩
  · have hz : 0 ≤ t - a := by linarith
    have ho : t - a ≤ 1 := by linarith
    have hp := mul_nonneg hz (by linarith : 0 ≤ a + 1)
    have hq := mul_le_mul ho (by linarith : a + 1 ≤ 2) (by linarith) zero_le_one
    rw [sub_self, zero_mul, add_zero]
    exact ⟨⟨⟨by nlinarith [sq_nonneg (t - a)],
      by nlinarith [mul_le_mul_of_nonneg_right ho hz]⟩, by norm_num⟩,
      ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · exact ⟨⟨⟨by nlinarith [sq_nonneg (t - 3)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]⟩, by norm_num⟩,
      ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end

end DriftClock
