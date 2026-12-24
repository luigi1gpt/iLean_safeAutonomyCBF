module

import Examples.PACBFForce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 124. Loss of a time-varying braking bound inside one hold

The origin of time is the start of a test ramp. The old maximal braking
force belongs to the initial box, yet it falls below every later lower
endpoint. This test is solely about (6.23), independently of a cost.
-/

open Set SafeAutonomyCBF.PACBF Examples.PACBFForce
open Examples.ACCResistance (table step positive)

namespace Counterexamples.PACBFForce

noncomputable section

theorem violation_eq {t : ℝ} (ht : t ∈ Icc 0 step) :
    limits.lower t - onset = 550341 / 20 * t := by
  rw [onset_eq, ForceBounds.lower]
  change -cd t * 1650 * (981 / 100) - _ = _
  rw [ramp ht]
  ring

theorem fails_after {t : ℝ} (ht : 0 < t) :
    onset ∉ (limits.box.atTime t).inputs := by
  intro h
  have hle := ((limits.mem_iff _ _).mp h).1
  rcases le_total t step with h₁ | h₁
  · have hv := violation_eq (t := t) ⟨ht.le, h₁⟩
    linarith
  · have hm : corrected ≤ limits.lower t :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (neg_le_neg (cd_anti h₁)) table.mass_pos.le)
        table.gravity_pos.le
    have hv := hm.trans hle
    norm_num [corrected_eq, onset_eq] at hv

theorem counterexample124 :
    (∀ t, 0 < cd t) ∧ (∃ K, LipschitzWith K cd) ∧
    cd 0 = 37 / 100 ∧ cd step = 1 / 5 ∧
    onset ∈ table.system.inputs ∧ onset ∈ (limits.box.atTime 0).inputs ∧
    (∀ t : ℝ, 0 < t → onset ∉ (limits.box.atTime t).inputs) ∧
    ¬limits.Holds 0 step onset ∧ corrected - onset = 550341 / 200 ∧
    limits.Holds 0 step corrected ∧
    (∀ u, limits.Holds 0 step u → corrected ≤ u) := by
  refine ⟨limits.brake_pos, cd_lip, ?_, ?_, static_of_mem onset_allowed, onset_allowed,
    fun _ ht ↦ fails_after ht, ?_, ?_, corrected_allowed, fun u hu ↦ ((holds_iff u).mp hu).1⟩
  · norm_num [cd, max_def]
  · norm_num [cd, step, max_def]
  · exact fun h ↦ fails_after positive.2.2.2 (h step (right_mem_Icc.mpr positive.2.2.2.le))
  · norm_num [corrected_eq, onset_eq]

/-- The generic Lipschitz tightening gives the sharp force for this ramp. -/
theorem sharp_margin : limits.lower 0 + 550341 / 20 * step = corrected ∧
    limits.Holds 0 step corrected := by
  have hl : LipschitzOnWith ⟨550341 / 20, by norm_num⟩ limits.lower (Icc 0 step) := by
    apply LipschitzOnWith.of_le_add_mul
    intro x hx y hy
    change limits.lower x ≤ limits.lower y + 550341 / 20 * dist x y
    rw [Real.dist_eq]
    linarith [violation_eq hx, violation_eq hy, le_abs_self (x - y)]
  have hu : LipschitzOnWith 0 limits.upper (Icc 0 step) :=
    (LipschitzWith.const table.upper).lipschitzOnWith
  have he : limits.lower 0 + 550341 / 20 * step = corrected := by
    change onset + _ = _
    norm_num [step, onset_eq, corrected_eq]
  refine ⟨he, limits.holds_of_margin hl hu ?_ ?_⟩
  · rw [sub_zero]
    exact he.le
  · change corrected + (0 : ℝ) * (step - 0) ≤ table.upper
    norm_num [corrected_eq, Examples.ACCResistance.limits.2]

end

end Counterexamples.PACBFForce
