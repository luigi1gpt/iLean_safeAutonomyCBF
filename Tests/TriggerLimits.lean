module

import ILeanSafeAutonomyCBF.EventDriven.Trigger
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Unit tests for the hypotheses of the scalar monitor in (7.18)

These are abstract signals at the monitor interface. No plant, derivative
identity between channels, or trajectory safety claim is assumed.
-/

open Set SafeAutonomyCBF.EventDriven

namespace TriggerLimits

noncomputable section

def traceOf (f : ℝ → ℝ) : Monitor Unit where
  e _ _ := 0
  de t _ := f t
  shift _ _ := 0
  w _ := 1
  v _ := 1
  s _ := 1

private theorem regular {f : ℝ → ℝ} (h : Continuous f) (T : Set ℝ) :
    (traceOf f).Regular T :=
  ⟨fun _ ↦ continuousOn_const, fun _ ↦ h.continuousOn, fun _ ↦ continuousOn_const⟩

def jump := traceOf (fun t ↦ if t < 1 then 0 else 2)

/-- A discontinuous channel can skip a face even from a strict initial margin. -/
theorem jump_misses :
    jump.Inside 0 ∧ (∀ t, ¬ jump.Hit t) ∧ ¬ jump.Within 1 ∧ ¬ jump.Regular (Icc 0 1) := by
  have hi : jump.Inside 0 := by norm_num [Monitor.Inside, jump, traceOf]
  have hn (t : ℝ) : ¬ jump.Hit t := by
    by_cases ht : t < 1 <;> norm_num [Monitor.Hit, jump, traceOf, ht]
  have hw : ¬ jump.Within 1 := by norm_num [Monitor.Within, jump, traceOf]
  exact ⟨hi, hn, hw, fun hc ↦ hw (Monitor.within_of_no_earlier hc hi
    (fun q _ ↦ hn q) (right_mem_Icc.mpr zero_le_one))⟩

def outward := traceOf (fun t ↦ 1 + t)

/-- Equality at the initial instant is excluded by a positive-delay test. -/
theorem boundary_start :
    outward.Regular (Ici 0) ∧ outward.Hit 0 ∧ outward.Within 0 ∧
      ∀ t > 0, ¬ outward.Hit t ∧ ¬ outward.Within t := by
  refine ⟨regular (continuous_const.add continuous_id') _, ?_, ?_, ?_⟩
  · norm_num [Monitor.Hit, outward, traceOf]
  · norm_num [Monitor.Within, outward, traceOf]
  · intro t ht
    have hp := add_pos zero_lt_one ht
    have hgt : 1 < 1 + t := lt_add_of_pos_right _ ht
    norm_num [Monitor.Hit, Monitor.Within, outward, traceOf, abs_of_pos hp, hgt.ne', hgt.not_ge]

def boundary := traceOf (fun _ ↦ 1)

/-- There are contacts at every positive time but no first positive one. -/
theorem no_least_contact :
    boundary.Regular (Ici 0) ∧ (∀ t, boundary.Hit t) ∧ ¬ ∃ b, FirstAfter boundary.Hit 0 b := by
  have hh (t : ℝ) : boundary.Hit t := .inr (.inl ⟨(), abs_one⟩)
  refine ⟨regular continuous_const _, hh, ?_⟩
  rintro ⟨b, hb, _, hn⟩
  obtain ⟨q, hq, hqb⟩ := exists_between hb
  exact hn q ⟨hq, hqb⟩ (hh q)

def tangent := traceOf (fun t ↦ 1 - (t - 1) ^ 2)

/-- A tangency is a trigger even though the trace stays in the closed box. -/
theorem contact_without_crossing :
    tangent.Regular (Icc 0 2) ∧ tangent.Inside 0 ∧ FirstAfter tangent.Hit 0 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 2, tangent.Within t := by
  have hr (T : Set ℝ) : tangent.Regular T :=
    regular (continuous_const.sub ((continuous_id'.sub continuous_const).pow 2)) T
  have hi : tangent.Inside 0 := by norm_num [Monitor.Inside, tangent, traceOf]
  have hp (t : ℝ) (h : t ∈ Icc (0 : ℝ) 2) : 0 ≤ 1 - (t - 1) ^ 2 := by
    nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  refine ⟨hr _, hi, (Monitor.first_iff (hr _) hi).mpr ⟨zero_lt_one, ?_, ?_⟩, ?_⟩
  · norm_num [Monitor.Inside, tangent, traceOf]
  · intro t ht hn
    apply hn
    have h := hp t ⟨ht.1.le, by linarith [ht.2]⟩
    have hlt : 1 - (t - 1) ^ 2 < 1 := sub_lt_self _ (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.2.ne))
    norm_num [Monitor.Inside, tangent, traceOf, abs_of_nonneg h, hlt]
  · intro t ht
    have h := hp t ht
    have hle : 1 - (t - 1) ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg _)
    norm_num [Monitor.Within, tangent, traceOf, abs_of_nonneg h, hle]

end

end TriggerLimits
