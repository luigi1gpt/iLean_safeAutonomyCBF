module

import Examples.ACCGapTrace
import ILeanSafeAutonomyCBF.EventDriven.GapPositive
import ILeanSafeAutonomyCBF.EventDriven.GapRegular
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Positive-speed holds for §7.3

A normalized test car moves at 1 − t/25 while the model stays at speed
one. Both distances are six. The range disturbance compensates the
speed error exactly, so the range error jet vanishes on this hold.
-/

open Set SafeAutonomyCBF.EventDriven.Gap Examples.UnknownACC
open Examples.ACC (gap)

namespace GapPositive

noncomputable section

def car : Examples.ACCResistance.Model where
  mass := 1
  vp := 1
  l₀ := 1
  gravity := 10
  cd := 1
  ca := 1
  f₀ := 1
  f₁ := 1
  f₂ := 1
  mass_pos := by norm_num
  lead_nonneg := by norm_num
  distance_pos := by norm_num
  gravity_pos := by norm_num
  cd_pos := by norm_num
  ca_pos := by norm_num
  coulomb_pos := by norm_num
  viscous_pos := by norm_num
  drag_pos := by norm_num

def v (t : ℝ) := 1 - t / 25

def H : Hold where
  A := car
  B := car
  mass := rfl
  lead := rfl
  h₁ := 0
  h₂ := 0
  u := 3
  s₁ t := -1 / 25 - 3 + car.resistance (v t)
  s₂ t := v t - 1
  s₃ _ := 1
  ds₂ _ := -1 / 25
  x t := (v t, 6)
  y _ := (1, 6)

theorem deriv_v (t : ℝ) : HasDerivAt v (-1 / 25) t := by
  simpa only [neg_div] using! (((hasDerivAt_id' t).div_const 25).const_sub 1)

theorem velocity (t : ℝ) :
    plant H.A (H.s₁ t) (H.s₂ t) (H.s₃ t) (H.x t) H.u = (-1 / 25, 0) := by
  simp [plant, H, car]
  ring

theorem nominal (t : ℝ) : adaptive H.B H.h₁ H.h₂ (H.y t) H.u = (0, 0) := by
  norm_num [adaptive, H, car, Examples.ACCResistance.Model.resistance, Real.sign_of_pos]

theorem run : H.Solves (Icc 0 1) := by
  constructor
  · intro t _
    change HasDerivWithinAt _ (plant H.A (H.s₁ t) (H.s₂ t) (H.s₃ t) (H.x t) H.u) _ _
    rw [velocity]
    exact ((deriv_v t).prodMk (hasDerivAt_const t (6 : ℝ))).hasDerivWithinAt
  · intro t _
    change HasDerivWithinAt _ (adaptive H.B H.h₁ H.h₂ (H.y t) H.u) _ _
    rw [nominal]
    exact (hasDerivAt_const t ((1, 6) : ℝ × ℝ)).hasDerivWithinAt
  · exact fun t _ ↦ ((deriv_v t).sub_const 1).hasDerivWithinAt

theorem support {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |H.s₁ t| ≤ 1 / 5 ∧ |H.s₂ t| ≤ 2 ∧ H.s₃ t ∈ Icc (9 / 10) 1 := by
  have hl : 24 / 25 ≤ v t := by unfold v; linarith [ht.2]
  have hu : v t ≤ 1 := by unfold v; linarith [ht.1]
  have hp : 0 < v t := by linarith
  simp only [H, ← car.moving_eq hp, Examples.ACCResistance.Model.movingResistance,
    abs_le, mem_Icc]
  simp only [car]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by norm_num⟩ <;> nlinarith

theorem reading (t : ℝ) : H.reading t = ⟨1, 5, 0, 0, 0⟩ := by
  rw [Hold.reading, velocity, nominal]
  norm_num [Hold.q, H, gap, car]

def B : Box := ⟨1, 5, 1 / 20, 1 / 20, 1 / 20, 1 / 20, 1 / 20, by norm_num⟩

def guard : Guard B H.reading (Icc 0 1) := by
  refine run.follows.guard B (fun _ ↦ 0) (fun _ ↦ 0) ?_ (fun _ ↦ le_rfl) ?_ ?_
  · intro t _
    simp only [reading]
    exact hasDerivWithinAt_const t _ _
  · intro t _ i
    rw [reading]
    cases i <;> norm_num [monitorSlope, Model.speedDrift, Hold.gapModel, H,
      car, Examples.ACCResistance.Model.resistance, Real.sign_of_pos]
  · intro i
    cases i <;> norm_num [reading, Box.signal, Box.radius, B]

theorem speeds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (H.y t).1 ∧ 0 < (H.x t).1 := by
  refine guard.positive_speeds (v := v) (ε := 1 / 25) (by norm_num) (by norm_num [B]) ?_ ht
  intro s hs
  rw [reading]
  change |1 - s / 25 - 1| ≤ 1 / 25
  exact abs_le.mpr (by constructor <;> linarith [hs.1, hs.2])

example {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (H.x t).1 ∧ car.movingResistance (H.x t).1 = car.resistance (H.x t).1 := by
  have hp := speed_pos_of_deceleration (v := v) (dv := fun _ ↦ -1 / 25) (D := 1 / 25)
    (fun s _ ↦ (deriv_v s).hasDerivWithinAt) (by intros; norm_num)
    (by norm_num) (by norm_num [v]) ht
  exact ⟨hp, car.moving_eq hp⟩

example : Follows {H.gapModel with drag := car.movingResistance} H.u H.reading (Icc 0 1) := by
  exact run.follows.replace_drag guard _ fun y hy ↦
    (car.moving_eq (B.positive_iff.mpr (by norm_num [B]) y hy)).symm

example : (H.x 0).1 ≠ (H.x 1).1 ∧ (H.x 1).1 < (H.y 1).1 := by norm_num [H, v]

theorem vertex : Minimum H.gapModel B (19 / 20) := by
  have hm := signed_quadratic_minimum (A := H.gapModel) (B := B)
    (c₀ := 1) (c₁ := 1) (c₂ := 1) (by norm_num [B]) (by norm_num) (fun _ _ ↦ rfl)
  norm_num [B, Hold.gapModel, H, car, min_def, max_def] at hm
  exact hm

def Q : Decision :=
  ⟨H.gapModel, B, 19 / 20, vertex, car.lower, car.upper, car.ordered,
    3, 1, 1, by norm_num, 1, by norm_num⟩

theorem feasible : H.u ∈ Q.qp.hard := by
  change car.lower ≤ H.u ∧ H.u ≤ min car.upper Q.cap
  rw [le_min_iff, Q.cap_iff]
  norm_num [Q, H, B, Box.corner, Hold.gapModel, Model.row, Model.rate, Reading.gap,
    Model.second, car, Examples.ACCResistance.Model.lower, Examples.ACCResistance.Model.upper,
    Examples.ACCResistance.Model.resistance, Real.sign_of_pos]

example : ∃ R : Hold, R.Solves (Icc 0 1) ∧ (R.x 0).1 ≠ (R.x 1).1 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, 0 < (R.y t).1 ∧ 0 < (R.x t).1 ∧ R.A.l₀ ≤ (R.x t).2 ∧
      0 ≤ R.q t + gap R.A.l₀ (R.x t) := by
  have hs := run.safe_hold (Q := Q) rfl rfl rfl guard feasible (by norm_num [H, car])
    (by norm_num [Hold.q, gap, H, car, v])
  exact ⟨H, run, by norm_num [H, v], fun t ht ↦
    ⟨(speeds ht).1, (speeds ht).2, hs.2 t ht⟩⟩

/-- A positive center is insufficient at equality of the speed and radius. -/
def touch : Box := {B with v := 1 / 20}

example : 0 ∈ touch.speeds ∧ ¬ (∀ y ∈ touch.speeds, 0 < y) ∧
    ¬ (∀ y ∈ touch.speeds, car.resistance y = car.movingResistance y) := by
  rw [touch.positive_iff]
  refine ⟨by norm_num [Box.speeds, touch, B], by norm_num [touch, B], ?_⟩
  exact mt (signed_quadratic_iff (c₁ := car.f₁) (c₂ := car.f₂)
    car.coulomb_pos.ne' touch).mp (by norm_num [touch, B])

end

end GapPositive
