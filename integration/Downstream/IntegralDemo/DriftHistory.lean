module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Alternating innovations with changing commands

On each segment t is elapsed time. A displacement of three triggers the
first two resets. The measured innovations +1 and -1 cancel. Adding their
sum to the previously corrected drift leaves the first correction in place.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open SafeAutonomyCBF.EventDriven.DriftHistory

namespace IntegralDemo.DriftHistory

noncomputable section

def plant (_ u : ℝ) := 2 + 2 * u

def model (a : ℝ) : ControlAffineSystem ℝ ℝ where
  f _ := a
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar (-1) 1).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def X (s u t : ℝ) := s + (2 + 2 * u) * t
def Y (s a u t : ℝ) := s + (a + u) * t
def coord (_ : Unit) := ContinuousLinearMap.id ℝ ℝ
def radius (_ : Unit) : ℝ := 5 / 4

def mon (s a u : ℝ) :=
  observe coord plant (model a) (X s u) (Y s a u) u 0 (fun _ ↦ 2) radius (fun _ ↦ 3)

theorem run (s a T : ℝ) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    IsJointRunOn plant (model a) (fun _ ↦ u) (X s u) (Y s a u) (Icc 0 T) := by
  refine ⟨fun _ _ ↦ InputBox.mem_scalar.mpr hu, ?_, ?_⟩
  · intro t _
    simpa only [mul_one] using!
      (((hasDerivAt_id' t).const_mul (2 + 2 * u)).const_add s).hasDerivWithinAt (s := Icc 0 T)
  · intro t _
    simpa only [mul_one] using!
      (((hasDerivAt_id' t).const_mul (a + u)).const_add s).hasDerivWithinAt (s := Icc 0 T)

/-- The displacement face occurs before either error face. -/
theorem segment (s a u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1)
    (hv : a + u = 3) (hr : |2 + u - a| = 1) :
    IsJointRunOn plant (model a) (fun _ ↦ u) (X s u) (Y s a u) (Icc 0 1) ∧
    FirstAfter (mon s a u).Hit 0 1 := by
  refine ⟨run _ _ _ hu, zero_lt_one, Or.inr (Or.inr ⟨(), ?_⟩), ?_⟩
  · norm_num [mon, observe, coord, Y, hv]
  intro t ht
  have hin : (mon s a u).Inside t := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · change |s + (2 + 2 * u) * t - (s + (a + u) * t)| < 2
      rw [show s + (2 + 2 * u) * t - (s + (a + u) * t) = (2 + u - a) * t by ring,
        abs_mul, hr, one_mul, abs_of_pos ht.1]
      linarith [ht.2]
    · change |2 + 2 * u - (a + u)| < 5 / 4
      rw [show 2 + 2 * u - (a + u) = 2 + u - a by ring, hr]
      norm_num
    · change |s + (a + u) * t - (s + (a + u) * 0)| < 3
      rw [hv, mul_zero, add_zero, add_sub_cancel_left, abs_of_pos (by linarith [ht.1])]
      linarith [ht.2]
  exact hin.not_hit

theorem contacts :
    FirstAfter (mon 0 2 1).Hit 0 1 ∧ FirstAfter (mon 4 3 0).Hit 0 1 :=
  ⟨(segment 0 2 1 (by norm_num) (by norm_num) (by norm_num)).2,
    (segment 4 3 0 (by norm_num) (by norm_num) (by norm_num)).2⟩

def samples (k : ℕ) : ℝ :=
  if k = 1 then 1 else if k = 2 then -1 else 0

theorem readings :
    (X 0 1 1, Y 0 2 1 1) = (4, 3) ∧ (X 4 0 1, Y 4 3 0 1) = (6, 7) ∧
    samples 1 = (mon 0 2 1).de 1 () ∧ samples 2 = (mon 4 3 0).de 1 () := by
  norm_num [X, Y, samples, mon, observe, coord, errorRate, plant, model, field]

theorem drifts :
    cumulative 2 samples 1 = 3 ∧ cumulative 2 samples 2 = 3 ∧
    rebuild 2 samples 1 = 3 ∧ rebuild 2 samples 2 = 2 ∧
    incremental 2 samples 1 = 3 ∧ incremental 2 samples 2 = 2 := by
  simp only [incremental_eq_rebuild]
  norm_num [cumulative, driftSum, rebuild, Finset.sum_range_succ, samples]

/-- At the first switch all three implementations produce a drift of three. -/
theorem first_reset :
    IsModelReset (model 2) (model 3) 4 3 4 (driftSum samples 1) ∧
    IsModelReset (model 2) (model 3) 4 3 4 (samples 1) ∧
    (mon 4 3 0).Inside 0 := by
  refine ⟨cumulative_reset (b := 2) (k := 0) rfl drifts.1.symm,
    incremental_reset (b := 2) (k := 0) rfl drifts.2.2.2.2.1.symm, ?_⟩
  norm_num [Monitor.Inside, mon, observe, coord, radius, stateError, X, Y, errorRate,
    plant, model, field]

theorem corrected_resets :
    IsModelReset (model 3) (model (rebuild 2 samples 2)) 6 7 6 (samples 2) ∧
    IsModelReset (model 3) (model (incremental 2 samples 2)) 6 7 6 (samples 2) :=
  ⟨rebuild_reset (b := 2) (k := 1) drifts.2.2.1.symm rfl,
    incremental_reset (b := 2) (k := 1) drifts.2.2.2.2.1.symm rfl⟩

theorem sample_two : samples 2 = plant 6 0 - field (model 3) 7 0 := by
  norm_num [samples, plant, model, field]

theorem residuals :
    plant 6 0 - field (model (rebuild 2 samples 2)) 6 0 = 0 ∧
    plant 6 (-1 / 2) - field (model (incremental 2 samples 2)) 6 (-1 / 2) = -1 / 2 := by
  obtain ⟨hr, hi⟩ := corrected_resets
  rw [sample_two] at hr hi
  refine ⟨hr.innovation_zero rfl, ?_⟩
  rw [hi.innovation_residual]
  norm_num [resetMismatch, plant, model]

/-- A half-unit command change leaves the corrected velocity error strictly
inside the radius. Both implementations produce the same next model. -/
theorem strict_corrected :
    (mon 6 (rebuild 2 samples 2) (-1 / 2)).Inside 0 ∧
    (mon 6 (incremental 2 samples 2) (-1 / 2)).Inside 0 := by
  rw [incremental_eq_rebuild, and_self]
  have hr := corrected_resets.1
  rw [sample_two] at hr
  have hm := hr.innovation_strict (-1 / 2) coord radius (by
    intro i
    norm_num [resetMismatch, plant, model, coord, radius])
  refine ⟨?_, ?_, ?_⟩
  · norm_num [mon, observe, coord, stateError, X, Y]
  · intro i
    simpa [mon, observe, X, Y, errorRate] using hm i
  · norm_num [mon, observe, coord, Y]

theorem next_run :
    IsJointRunOn plant (model (rebuild 2 samples 2)) (fun _ ↦ -1 / 2)
      (X 6 (-1 / 2)) (Y 6 (rebuild 2 samples 2) (-1 / 2)) (Icc 0 2) :=
  run _ _ _ (by norm_num)

/-- Under the same switch the full-history rule leaves a larger error.
The earlier sample and the signed mismatch reinforce one another. -/
theorem repeated_failure :
    plant 6 (-1 / 2) - field (model (cumulative 2 samples 2)) 6 (-1 / 2) = -3 / 2 ∧
    ¬ (mon 6 (cumulative 2 samples 2) (-1 / 2)).Inside 0 ∧
    ¬ (mon 6 (cumulative 2 samples 2) (-1 / 2)).Within 0 := by
  have hr : IsModelReset (model 3) (model (cumulative 2 samples 2)) 6 7 6
      (driftSum samples 2) := cumulative_reset (b := 2) (k := 1) drifts.1.symm rfl
  have hf : ¬ ∀ i, |coord i (plant 6 (-1 / 2) -
      field (model (cumulative 2 samples 2)) 6 (-1 / 2))| < radius i := by
    rw [hr.strict_sum_iff sample_two]
    intro h
    have := h ()
    norm_num [coord, radius, resetMismatch, plant, model, Finset.sum_range_succ, samples] at this
  have he : plant 6 (-1 / 2) - field (model (cumulative 2 samples 2)) 6 (-1 / 2) = -3 / 2 := by
    rw [hr.residual_sum plant 0 (-1 / 2) sample_two]
    norm_num [resetMismatch, plant, model, Finset.sum_range_succ, samples]
  refine ⟨he, fun h ↦ hf ?_, fun h ↦ ?_⟩
  · simpa only [mon, observe, X, Y, errorRate, mul_zero, add_zero] using h.2.1
  have hle := h.2.1 ()
  simp only [mon, observe, X, Y, errorRate, mul_zero, add_zero] at hle
  rw [he] at hle
  norm_num [coord, radius] at hle

/-- The corrected command runs for two seconds before the next displacement hit. -/
theorem next_hit : FirstAfter (mon 6 (rebuild 2 samples 2) (-1 / 2)).Hit 0 2 := by
  rw [drifts.2.2.2.1]
  refine ⟨by norm_num, Or.inr (Or.inr ⟨(), ?_⟩), ?_⟩
  · norm_num [mon, observe, coord, Y]
  intro t ht
  have hin : (mon 6 2 (-1 / 2)).Inside t := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · change |X 6 (-1 / 2) t - Y 6 2 (-1 / 2) t| < 2
      unfold X Y
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    · norm_num [mon, observe, coord, radius, errorRate, plant, field, model]
    · change |Y 6 2 (-1 / 2) t - Y 6 2 (-1 / 2) 0| < 3
      unfold Y
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
  exact hin.not_hit

end

end IntegralDemo.DriftHistory
