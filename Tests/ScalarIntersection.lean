module

import ILeanSafeAutonomyCBF.OptimalControl.ScalarIntersection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Simultaneous scalar hard rows in §8.2.2.2

Test opposed slopes 2 and −1 together with a constant row. The disturbance
radius M is charged to every row before choosing a single actuator command.
-/

open Set SafeAutonomyCBF

namespace ScalarIntersection

noncomputable section

def slope : Option Bool → ℝ
  | none => 2
  | some false => -1
  | some true => 0

def offset : Option Bool → ℝ
  | none => 1
  | some false => 1
  | some true => 2

theorem joint_budget_iff (M : ℝ) :
    (∃ u ∈ Icc (-1 : ℝ) 1, ∀ i, M ≤ slope i * u + offset i) ↔ M ≤ 1 := by
  have hh := scalar_budget_iff (l := -1) (h := 1) (a := slope) (b := offset)
    (c := fun _ ↦ 1) (M := M)
  simp only [one_mul] at hh
  rw [hh]
  constructor
  · rintro ⟨_, _, _, _, hp⟩
    have h := hp none (some false) (by norm_num [slope]) (by norm_num [slope])
    norm_num [slope, offset] at h
    linarith
  · intro hm
    refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
    · rintro (_ | (_ | _)) <;> norm_num [slope, offset]
      linarith
    · rintro (_ | (_ | _)) <;> norm_num [slope, offset]
      linarith
    · rintro (_ | (_ | _)) <;> norm_num [slope, offset]
      linarith
    · rintro (_ | (_ | _)) (_ | (_ | _)) <;> norm_num [slope, offset]
      linarith

theorem conflict :
    (∀ i, ∃ u ∈ Icc (-1 : ℝ) 1, 2 ≤ slope i * u + offset i) ∧
    ¬ (∃ u ∈ Icc (-1 : ℝ) 1, ∀ i, 2 ≤ slope i * u + offset i) := by
  refine ⟨?_, by rw [joint_budget_iff]; norm_num⟩
  rintro (_ | (_ | _))
  · exact ⟨1, by norm_num, by norm_num [slope, offset]⟩
  · exact ⟨-1, by norm_num, by norm_num [slope, offset]⟩
  · exact ⟨1, by norm_num, by norm_num [slope, offset]⟩

theorem boundary :
    ∀ u ∈ Icc (-1 : ℝ) 1, (∀ i, 1 ≤ slope i * u + offset i) ↔ u = 0 := by
  intro u _
  constructor
  · intro h
    have hl := h none
    have hu := h (some false)
    norm_num [slope, offset] at hl hu
    linarith
  · rintro rfl (_ | (_ | _)) <;> norm_num [slope, offset]

theorem constant_row (d : ℝ) :
    (∃ u ∈ Icc (0 : ℝ) 0, ∀ _ : Unit, 0 ≤ (0 : ℝ) * u + d) ↔ 0 ≤ d := by
  rw [scalar_intersection_iff (a := fun _ : Unit ↦ 0) (b := fun _ ↦ d)]
  simp

theorem empty_rows (l h : ℝ) :
    (∃ u ∈ Icc l h, ∀ i : Empty, 0 ≤ (0 : ℝ) * u + i.elim) ↔ l ≤ h := by
  rw [scalar_intersection_iff (a := fun _ : Empty ↦ 0) (b := fun i ↦ i.elim)]
  simp

/-- The set of row thresholds has no maximum. Its supremum is still feasible. -/
theorem infinite_rows :
    ∃ u ∈ Icc (0 : ℝ) 1, ∀ i : Iio (1 : ℝ), 0 ≤ 1 * u + -i.val := by
  refine (scalar_intersection_iff (a := fun _ : Iio (1 : ℝ) ↦ 1)
    (b := fun i ↦ -i.val)).mpr ⟨zero_le_one, ?_, ?_, ?_, ?_⟩
  · simp
  · intro i _
    simpa [← sub_eq_add_neg] using sub_nonneg.mpr i.property.le
  · simp
  · simp

end

end ScalarIntersection
