module

import all Tests.RatePlant
import all Tests.RateConstants
import all Tests.RateOptimum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 161: the proposed lower bound for Event 2

The two velocities vary in opposite directions. From identical states and
zero velocity mismatch the first rate face is reached at 1/3. The physical
barrier stays nonnegative. No assertion of finite-time event accumulation
is needed to disprove a lower bound on a single hold.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open RatePlant RateOptimum

namespace Counterexamples.RateDifference

noncomputable section

/-- All four state and displacement faces have ample slack up to contact. -/
theorem slow_faces {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 3)) :
    (∀ i, |mon.e t i| ≤ t) ∧ ∀ i, |mon.shift t i| ≤ t := by
  have ht₂ : 3 * t ^ 2 ≤ t := by nlinarith [mul_le_mul_of_nonneg_left ht.2 ht.1]
  rw [Fin.forall_fin_two, Fin.forall_fin_two, e0, e1, shift0, shift1, abs_zero,
    abs_of_nonneg ht.1]
  refine ⟨⟨abs_le.mpr ⟨?_, ?_⟩, ht.1⟩, abs_le.mpr ⟨?_, ?_⟩, le_rfl⟩ <;>
    nlinarith [ht.1, sq_nonneg t]

theorem other_strict {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 3)) :
    (∀ i, |mon.e t i| < mon.w i) ∧ |mon.de t 1| < mon.v 1 ∧
      ∀ i, |mon.shift t i| < mon.s i := by
  have h : t < 2 := by linarith [ht.2]
  exact ⟨fun i ↦ lt_of_le_of_lt ((slow_faces ht).1 i) h, by norm_num [de1],
    fun i ↦ lt_of_le_of_lt ((slow_faces ht).2 i) h⟩

theorem inside {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 3)) : mon.Inside t := by
  obtain ⟨he, h₁, hs⟩ := other_strict ⟨ht.1, ht.2.le⟩
  refine ⟨he, ?_, hs⟩
  rw [Fin.forall_fin_two]
  refine ⟨?_, h₁⟩
  rw [de0, v_eq, abs_of_nonneg (mul_nonneg (by norm_num) ht.1)]
  linarith [ht.2]

theorem start : mon.Inside 0 := inside ⟨le_rfl, by norm_num⟩

theorem contact : |mon.de (1 / 3) 0| = mon.v 0 := by
  norm_num [de0]

/-- First among all three event types, and specifically the first Event 2. -/
theorem first : FirstAfter mon.Hit 0 (1 / 3) :=
  ⟨by norm_num, Or.inr (Or.inl ⟨0, contact⟩),
    fun _ ht ↦ (inside ⟨ht.1.le, ht.2⟩).not_hit⟩

theorem first_rate : FirstAfter (fun t ↦ ∃ i, |mon.de t i| = mon.v i) 0 (1 / 3) :=
  ⟨first.1, ⟨0, contact⟩, fun t ht h ↦ first.2.2 t ht (Or.inr (Or.inl h))⟩

theorem segment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 3)) :
    mon.Within t ∧ ¬ mon.VectorHit t := by
  refine ⟨Monitor.within_of_no_earlier (regular _) start first.2.2 ht, ?_⟩
  obtain ⟨he, hd, hs⟩ := other_strict ht
  rintro (h | h | h)
  · exact (he 0).ne (h 0)
  · exact hd.ne (h 1)
  · exact (hs 0).ne (h 0)

/-- The coordinate constants are the *least* admissible ones. The
extrema and minimum radius are taken over the actual index family. -/
theorem data :
    (∀ i : Fin 2, IsLeast {K : NNReal | LipschitzWith K (fun z ↦ c i (plant z 1))}
      (![2, 0] i)) ∧
    (∀ i : Fin 2, IsLeast {K : NNReal | LipschitzWith K (fun z ↦ c i (field model z 1))}
      (![1, 0] i)) ∧
    IsGreatest (range (![2, 0] : Fin 2 → NNReal)) 2 ∧
    IsLeast (range (![1, 0] : Fin 2 → NNReal)) 0 ∧ IsLeast (range mon.v) 1 := by
  refine ⟨plant_least 1, model_least 1, ⟨⟨0, rfl⟩, ?_⟩, ⟨⟨1, rfl⟩, ?_⟩, ⟨⟨0, rfl⟩, ?_⟩⟩
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> norm_num
  · intro k _
    exact bot_le
  · rintro _ ⟨i, rfl⟩
    exact le_rfl

/-- Even using only the first coordinate, or the two full vector constants,
would give a lower bound of one. Both proposed lower bounds fail. -/
theorem failure {T : ℝ} (h : FirstAfter mon.Hit 0 T) :
    T - 0 < 1 / (2 - 0) ∧ T - 0 < 1 / (2 - 1) := by
  rw [h.unique first]
  norm_num

theorem counterexample161 :
    x 0 = 0 ∧ y 0 = 0 ∧ (∀ i, mon.de 0 i = 0) ∧ mon.Inside 0 ∧
    MatchesOutput plant model (c 1) univ univ 1 ∧
    IsJointRunOn plant model (fun _ ↦ 1) x y (Icc 0 (1 / 3)) ∧
    Exact C model id Q.dir Q.R ∧ (∀ u, Q.R.row u = u () - 1) ∧
    (∀ z, Q.point.IsOptimal z ↔ z = (fun _ ↦ 1, 0)) ∧
    (∀ z, Q.point.IsOptimal z → command Q.dir z.1 = 1) ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 3), mon.Within t ∧ 0 ≤ c 1 (x t) ∧
      derivWithin (stateError x y) (Icc 0 (1 / 3)) t = vec (3 * t) 0) ∧
    FirstAfter mon.Hit 0 (1 / 3) ∧
    FirstAfter (fun t ↦ ∃ i, |mon.de t i| = mon.v i) 0 (1 / 3) ∧
    (∀ i : Fin 2, IsLeast {K : NNReal | LipschitzWith K (fun z ↦ c i (plant z 1))}
      (![2, 0] i)) ∧
    (∀ i : Fin 2, IsLeast {K : NNReal | LipschitzWith K (fun z ↦ c i (field model z 1))}
      (![1, 0] i)) ∧
    IsGreatest (range (![2, 0] : Fin 2 → NNReal)) 2 ∧
    IsLeast (range (![1, 0] : Fin 2 → NNReal)) 0 ∧ IsLeast (range mon.v) 1 ∧
    ¬ (1 / (2 - 0) : ℝ) ≤ 1 / 3 - 0 ∧ ¬ (1 / (2 - 1) : ℝ) ≤ 1 / 3 - 0 := by
  obtain ⟨hp, hm, hL, hA, hv⟩ := data
  exact ⟨x_initial, y_initial, by norm_num [Fin.forall_fin_two, de0, de1], start,
    matched, run _, envelope, row, RateOptimum.unique, fun _ h ↦ command_eq_one h,
    fun _ ht ↦ ⟨(segment ht).1, safe ht.1, error_deriv first.1 ht⟩,
    first, first_rate, hp, hm, hL, hA, hv, (failure first).1.not_ge, (failure first).2.not_ge⟩

end

end Counterexamples.RateDifference
