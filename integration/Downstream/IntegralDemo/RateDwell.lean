module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A sharp dwell bound with a nonzero initial velocity error

Both states start at zero and use the held input 1. The plant's first
velocity starts at 1/2 and increases at unit speed. The model's first
velocity stays zero. Of the six observed faces, only the first velocity
error reaches its threshold at time 1/2.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace IntegralDemo.RateDwell

noncomputable section

abbrev E := ℝ × ℝ

def plant (z : E) (u : ℝ) : E := (1 / 2 + z.2, u)

def model : ControlAffineSystem E ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := Icc 0 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def coord : Bool → E →L[ℝ] ℝ
  | false => ContinuousLinearMap.fst ℝ ℝ ℝ
  | true => ContinuousLinearMap.snd ℝ ℝ ℝ

def x (t : ℝ) : E := (t / 2 + t * t / 2, t)
def y (t : ℝ) : E := (0, t)

def mon := observe coord plant model x y 1 0 (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 2)

theorem run : IsJointRunOn plant model (fun _ ↦ 1) x y (Icc 0 (1 / 2)) := by
  refine ⟨fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
  · intro t _
    have h := hasDerivAt_id' t
    have hx : HasDerivAt (fun s : ℝ ↦ s / 2 + s * s / 2) (1 / 2 + t) t := by
      convert (h.div_const 2).add ((h.mul h).div_const 2) using 1
      ring
    exact (hx.prodMk h).hasDerivWithinAt
  · intro t _
    change HasDerivWithinAt y ((0 : E) + (0, 1)) _ t
    rw [zero_add]
    exact ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id' t)).hasDerivWithinAt

theorem rate (t : ℝ) : mon.de t false = 1 / 2 + t := by
  simp [mon, observe, coord, errorRate, plant, field, model, x]

theorem other_strict {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    (∀ i, |mon.e t i| < mon.w i) ∧ |mon.de t true| < mon.v true ∧
      ∀ i, |mon.shift t i| < mon.s i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | _) <;> norm_num [mon, observe, coord, stateError, x, y]
    rw [abs_lt]
    constructor <;> nlinarith [ht.1, ht.2]
  · norm_num [mon, observe, coord, errorRate, plant, field, model]
  · rintro (_ | _) <;> norm_num [mon, observe, coord, y]
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2]

theorem inside {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 2)) : mon.Inside t := by
  obtain ⟨he, hd, hs⟩ := other_strict ⟨ht.1, ht.2.le⟩
  refine ⟨he, ?_, hs⟩
  rintro (_ | _)
  · rw [rate, abs_lt]
    change -(1 : ℝ) < _ ∧ _ < 1
    constructor <;> linarith [ht.1, ht.2]
  · exact hd

theorem initial : x 0 = y 0 ∧ mon.Inside 0 ∧ mon.de 0 false = 1 / 2 :=
  ⟨by simp [x, y], inside ⟨le_rfl, by norm_num⟩, by rw [rate, add_zero]⟩

theorem contact : |mon.de (1 / 2) false| = mon.v false := by
  rw [rate]
  norm_num [mon, observe]

theorem first : FirstAfter mon.Hit 0 (1 / 2) :=
  ⟨by norm_num, .inr (.inl ⟨false, contact⟩), fun _ ht ↦ (inside ⟨ht.1.le, ht.2⟩).not_hit⟩

private theorem plant_lip :
    LipschitzOnWith 1 (fun z ↦ coord false (plant z 1)) univ := by
  change LipschitzOnWith 1 (fun z : E ↦ 1 / 2 + z.2) univ
  have h : LipschitzWith 1 (@Prod.snd ℝ ℝ) := LipschitzWith.prod_snd
  simpa only [zero_add] using ((LipschitzWith.const (1 / 2 : ℝ)).add h).lipschitzOnWith

private theorem model_lip :
    LipschitzOnWith 0 (fun z ↦ coord false (field model z 1)) univ := by
  change LipschitzOnWith 0 (fun _ : E ↦ (0 : ℝ) + 0) univ
  exact (LipschitzWith.const _).lipschitzOnWith

private theorem plant_speed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    ‖plant (x t) 1‖ ≤ 1 := by
  norm_num [Prod.norm_def, plant, x, max_le_iff, Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2]

private theorem model_speed (t : ℝ) (_ : t ∈ Icc (0 : ℝ) (1 / 2)) :
    ‖field model (y t) 1‖ ≤ 1 := by
  norm_num [field, model, Prod.norm_def]

/-- Spatial Lipschitz constants 1 and 0 and speeds bounded by 1 give
unit growth in time for the first velocity error. -/
theorem face : FaceDwell (fun t ↦ mon.de t false) (mon.v false) 0 (1 / 2)
    (mon.v false - |mon.de 0 false|) 1 := by
  have h := run.rate_face (VF := 1) (VA := 1) (coord false) (mon.v false)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) plant_lip model_lip plant_speed model_speed
  simp only [NNReal.coe_one, NNReal.coe_zero, one_mul, zero_mul, add_zero] at h
  exact h

theorem growth {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    |mon.de t false - mon.de 0 false| ≤ t := by
  simpa only [sub_zero, one_mul] using face.growth t ht

/-- The direct contact theorem also certifies that the bound is positive. -/
theorem dwell :
    0 < (mon.v false - |mon.de 0 false|) / 1 ∧
      (mon.v false - |mon.de 0 false|) / 1 ≤ 1 / 2 - 0 := by
  have h := run.rate_dwell_le (VF := 1) (VA := 1) (coord false) (r := mon.v false)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) plant_lip model_lip plant_speed model_speed
    (initial.2.1.2.1 false) first.1.le contact
  simp only [NNReal.coe_one, NNReal.coe_zero, one_mul, zero_mul, add_zero] at h
  exact h.2

/-- The first contact attains (1 - 1/2)/1. Ignoring the initial
velocity error would predict a full unit of dwell time. -/
theorem sharp {b : ℝ} (hb : FirstAfter mon.Hit 0 b) :
    (mon.v false - |mon.de 0 false|) / 1 = b - 0 ∧ b - 0 < mon.v false / 1 := by
  rw [hb.unique first]
  refine ⟨le_antisymm (face.dwell_le zero_lt_one first.1.le contact) ?_, ?_⟩
  · rw [initial.2.2]
    norm_num [mon, observe]
  · norm_num [mon, observe]

end

end IntegralDemo.RateDwell
