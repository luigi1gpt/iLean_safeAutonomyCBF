module

import ILeanSafeAutonomyCBF.EventDriven.RateDwell
import all Tests.RatePlant
import all Tests.RateConstants
import all Tests.Counterexamples.RateDifference
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Two valid estimates on the very same hold as counterexample 161

Bounding both vector speeds by two gives 1/6. Using the observed velocities
directly gives 1/3, sharp even for the first contact among all six faces.
-/

open Set SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven RatePlant
open Counterexamples.RateDifference

namespace RateBounds

noncomputable section

/-- Use the sharp spatial constants and verified speed bounds, with no
time derivative of the velocity error as an input. -/
theorem spatial :
    FaceDwell (fun t ↦ mon.de t 0) 1 0 (1 / 3) 1 6 ∧
    0 < (1 / 6 : ℝ) ∧ 1 / 6 ≤ 1 / 3 - (0 : ℝ) := by
  have hf : LipschitzWith 2 (fun z ↦ c 0 (plant z 1)) := (plant_least 1 0).1
  have hg : LipschitzWith 1 (fun z ↦ c 0 (field model z 1)) := (model_least 1 0).1
  have vx : ∀ t ∈ Icc (0 : ℝ) (1 / 3), ‖plant (x t) 1‖ ≤ ((2 : NNReal) : ℝ) :=
    fun _ ht ↦ by simpa using plant_speed ht
  have vy : ∀ t ∈ Icc (0 : ℝ) (1 / 3), ‖field model (y t) 1‖ ≤ ((2 : NNReal) : ℝ) :=
    fun _ ht ↦ by simpa using model_speed ht
  have hs := (run _).rate_face (c 0) 1 (mapsTo_univ _ _) (mapsTo_univ _ _)
    hf.lipschitzOnWith hg.lipschitzOnWith vx vy
  have hd := (run _).rate_dwell_le (c 0) (r := 1) (mapsTo_univ _ _) (mapsTo_univ _ _)
    hf.lipschitzOnWith hg.lipschitzOnWith vx vy (start.2.1 0) first.1.le contact
  have hz : c 0 (errorRate plant model (x 0) (y 0) 1) = 0 := by norm_num [rate_eq]
  simp only [hz, abs_zero, sub_zero, NNReal.coe_ofNat, NNReal.coe_one,
    one_mul, show (2 : ℝ) * 2 + 2 = 6 by norm_num] at hs hd
  exact ⟨hs, by simpa only [sub_zero] using hd.2⟩

/-- Direct temporal estimates on the two observed components add to three. -/
theorem temporal : FaceDwell (fun t ↦ mon.de t 0) 1 0 (1 / 3) 1 3 := by
  let p (t : ℝ) := c 0 (plant (x t) 1)
  let q (t : ℝ) := c 0 (field model (y t) 1)
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 3)) : |p t - p 0| ≤ 2 * (t - 0) := by
    simp [p, plant, x, abs_of_nonneg ht.1]
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 3)) : |q t - q 0| ≤ 1 * (t - 0) := by
    simp [q, field_eq, y, abs_of_nonneg ht.1]
  have h := FaceDwell.of_sub_growth 1 hp hq
  have he : (fun t ↦ p t - q t) = fun t ↦ mon.de t 0 := by
    funext t
    simp [p, q, mon, observe, errorRate]
  have h₀ : p 0 - q 0 = 0 := by simp [p, q, field_eq, plant, x, y]
  rw [he, h₀, abs_zero, sub_zero, show (2 : ℝ) + 1 = 3 by norm_num] at h
  exact h

theorem sharp_growth :
    IsLeast {L : ℝ | FaceDwell (fun t ↦ mon.de t 0) 1 0 (1 / 3) 1 L} 3 := by
  refine ⟨temporal, ?_⟩
  intro L (h : FaceDwell _ _ _ _ _ _)
  have h' := h.growth (1 / 3) ⟨first.1.le, le_rfl⟩
  norm_num [de0] at h'
  linarith

theorem constant_face :
    FaceDwell (fun t ↦ mon.de t 1) 1 0 (1 / 3) 1 0 := by
  constructor
  · norm_num [de1]
  · intro t _
    norm_num [de1]

theorem constant_strict {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 3)) :
    |mon.de t 1| < 1 :=
  constant_face.no_hit_of_nonpos one_pos le_rfl ht

/-- Certify all three event families. At the same initial time, the slow
faces get growth one and the inactive rate coordinate gets growth zero. -/
theorem all_faces {b : ℝ} (h : FirstAfter mon.Hit 0 b) : 1 / 3 ≤ b - 0 := by
  by_cases hb : b ≤ 1 / 3
  · have sub : Icc 0 b ⊆ Icc (0 : ℝ) (1 / 3) := Icc_subset_Icc le_rfl hb
    apply Monitor.dwell_le_of_faces start h
    · intro i
      have hz : mon.e 0 i = 0 := by
        have h := (slow_faces ⟨le_rfl, first.1.le⟩).1 i
        exact abs_nonpos_iff.mp h
      refine ⟨1, ⟨by simp, fun t ht ↦ ?_⟩, by norm_num [hz]⟩
      simpa only [hz, sub_zero, one_mul] using (slow_faces (sub ht)).1 i
    · rw [Fin.forall_fin_two]
      constructor
      · refine ⟨3, ?_, by norm_num [de0]⟩
        rw [v_eq, de0, mul_zero, abs_zero, sub_zero]
        exact ⟨temporal.margin, fun t ht ↦ temporal.growth t (sub ht)⟩
      · refine ⟨0, ?_, by norm_num [de1]⟩
        rw [v_eq, de1, abs_zero, sub_zero]
        exact ⟨constant_face.margin, fun t ht ↦ constant_face.growth t (sub ht)⟩
    · intro i
      have hz : mon.shift 0 i = 0 := by
        have h := (slow_faces ⟨le_rfl, first.1.le⟩).2 i
        exact abs_nonpos_iff.mp h
      refine ⟨1, ⟨by simp, fun t ht ↦ ?_⟩, by norm_num [hz]⟩
      simpa only [hz, sub_zero, one_mul] using (slow_faces (sub ht)).2 i
  · linarith

/-- The first positive-delay contact realizes the direct lower bound. -/
theorem comparison {b : ℝ} (h : FirstAfter mon.Hit 0 b) :
    0 < (1 / 6 : ℝ) ∧ 1 / 6 < b - 0 ∧ 1 / 3 = b - 0 ∧
      b - 0 < 1 / (2 - 0) ∧ b - 0 < 1 / (2 - 1) := by
  refine ⟨spatial.2.1, ?_, ?_, failure h⟩
  · linarith [all_faces h]
  · have hd := temporal.dwell_le (by norm_num) first.1.le contact
    rw [h.unique first]
    exact le_antisymm hd (sub_zero _).le

end

end RateBounds
