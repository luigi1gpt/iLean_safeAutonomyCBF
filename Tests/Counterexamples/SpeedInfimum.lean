module

import Examples.ACCResistance
import ILeanSafeAutonomyCBF.EventDriven.GapInfimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 167: a closed speed box without a minimizing speed

The nominal speed is positive but the independent box includes reverse
speeds. The obstruction is specific to an attained-minimum certificate.
It makes no claim that a vehicle actually reverses or a robust input fails.
-/

open Set SafeAutonomyCBF.EventDriven.Gap

namespace Counterexamples.SpeedInfimum

noncomputable section

def car : Examples.ACCResistance.Model :=
  ⟨1, 1, 1, 10, 1, 1, 1, 1, 1, one_pos, zero_le_one, one_pos, by norm_num,
    one_pos, one_pos, one_pos, one_pos, one_pos⟩

def A : Model := ⟨car.mass, car.mass_pos, car.resistance, car.vp, 0, 0⟩

def B : Box := ⟨1 / 40, 2, 1 / 20, 1 / 20, 1 / 20, 1 / 20, 1 / 20, by norm_num⟩

theorem normalized (v : ℝ) :
    A.drag v / A.mass - 2 * v = Real.sign v - v + v ^ 2 := by
  simp [A, car, Examples.ACCResistance.Model.resistance]
  ring

theorem infimum :
    IsGLB ((fun v ↦ A.drag v / A.mass - 2 * v) '' B.speeds) (-1) ∧ ¬ ∃ v, Minimum A B v :=
  unit_signed_infimum (by norm_num [B]) (by norm_num [B]) (fun v _ ↦ normalized v)

theorem counterexample167 :
    0 < B.v ∧ B.speeds = Icc (-(1 / 40)) (3 / 40) ∧
    (∀ v, A.drag v / A.mass - 2 * v = Real.sign v - v + v ^ 2) ∧
    A.drag 0 = 0 ∧
    IsGLB ((fun v ↦ A.drag v / A.mass - 2 * v) '' B.speeds) (-1) ∧
    (∀ v ∈ B.speeds, -1 < A.drag v / A.mass - 2 * v) ∧
    (¬ ∃ v, Minimum A B v) ∧ ¬ ∃ Q : Decision, Q.A = A ∧ Q.B = B := by
  obtain ⟨hl, hn⟩ := infimum
  refine ⟨by norm_num [B], by norm_num [B, Box.speeds], normalized,
    by simp [A, car, Examples.ACCResistance.Model.resistance], hl, ?_, hn, ?_⟩
  · intro v hv
    apply (hl.1 (show A.drag v / A.mass - 2 * v ∈
        (fun y ↦ A.drag y / A.mass - 2 * y) '' B.speeds from ⟨_, hv, rfl⟩)).lt_of_ne
    intro he
    apply hn
    refine ⟨v, hv, fun y hy ↦ ?_⟩
    rw [← he]
    exact hl.1 ⟨y, hy, rfl⟩
  rintro ⟨Q, ha, hb⟩
  exact hn ⟨Q.vertex, by rw [← ha, ← hb]; exact Q.minimum⟩

/-- A right endpoint at rest still allows approach from below. -/
theorem touching_left :
    let D := { B with v := -(1 / 20) }
    D.v + D.sv = 0 ∧
    IsGLB ((fun v ↦ A.drag v / A.mass - 2 * v) '' D.speeds) (-1) ∧ ¬ ∃ v, Minimum A D v := by
  dsimp only
  exact ⟨by norm_num [B], unit_signed_infimum (by norm_num [B]) (by norm_num [B])
    (fun v _ ↦ normalized v)⟩

/-- If zero is the left endpoint instead, the signed law attains zero. -/
theorem touching_right :
    let D := { B with v := 1 / 20 }
    D.v - D.sv = 0 ∧ Minimum A D 0 := by
  refine ⟨by norm_num [B], by norm_num [Box.speeds, B], fun y hy ↦ ?_⟩
  have hn : 0 ≤ y := (by norm_num [B] : 0 ≤ (1 / 20 : ℝ) - B.sv).trans hy.1
  rcases hn.eq_or_lt with rfl | hp
  · exact le_rfl
  rw [normalized, normalized, Real.sign_of_pos hp, Real.sign_zero]
  linarith only [sq_nonneg (y - 1 / 2)]

/-- Strictly negative speeds allow the original quadratic certificate,
with the sign of the constant coefficient reversed. -/
theorem negative : Minimum A { B with v := -(1 / 10) } (-(1 / 20)) := by
  let D := { B with v := -(1 / 10) }
  have hf : ∀ y ∈ D.speeds, A.drag y = -1 + 1 * y + 1 * y ^ 2 := by
    intro y hy
    have hn : y < 0 := lt_of_le_of_lt hy.2 (by norm_num [D, B])
    simp [A, car, Examples.ACCResistance.Model.resistance, Real.sign_of_neg hn]
  have hm := quadratic_minimum one_pos hf
  norm_num [D, B, A, car, min_def, max_def] at hm ⊢
  exact hm

/-- A tie is attainable even on a crossing box. Only the positive branch
can witness the value -1/8. -/
theorem tie :
    let D : Box := ⟨0, 2, 1, 0, 0, 0, 0, by norm_num⟩
    let C := { car with f₀ := 1 / 8, coulomb_pos := by norm_num }
    let P := { A with drag := C.resistance }
    D.rightFloor (1 / 8) 1 1 = -(1 / 8) ∧ Minimum P D (1 / 2) := by
  intro D C P
  have H : CrossingDrag P D (1 / 8) 1 1 := by
    refine ⟨by norm_num [D], by norm_num [D], by norm_num, zero_le_one, one_pos, fun y _ ↦ ?_⟩
    simp [P, C, A, car, Examples.ACCResistance.Model.resistance]
    ring
  have he : D.rightFloor (1 / 8) 1 1 = -(1 / 8) := by
    norm_num [D, Box.rightFloor, Box.rightVertex, min_def]
  have hr : D.rightVertex 1 1 = 1 / 2 := by norm_num [D, Box.rightVertex, min_def]
  exact ⟨he, hr ▸ H.minimum_at he.le⟩

end

end Counterexamples.SpeedInfimum
