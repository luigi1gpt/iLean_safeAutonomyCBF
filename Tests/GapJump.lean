module

import ILeanSafeAutonomyCBF.EventDriven.GapSwitch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sharp jump threshold and a conservative predicted reserve

With zero relative speed and a unit gap, a drop by one is admissible.
This check uses a static hold to distinguish the exact switch test from
the bound available using only a nonnegative robust row.
-/

open Set SafeAutonomyCBF.EventDriven.Gap

namespace GapJump

noncomputable section

theorem equality_case :
    (0 : ℝ) ≤ -1 + 1 ∧ ¬ ∃ q : ℝ, 0 = q ∧ -1 = q := by
  have h := physical_rate_jump (σ₀ := 0) (σ₁ := -1) (lead := 1) (v := 1)
    (q₀ := 0) (q₁ := -1) (by norm_num) (by norm_num)
  rw [layer_jump_iff h, shared_rate_iff h]
  norm_num

theorem excess (ε : ℝ) (he : 0 < ε) :
    ¬ ∀ δ : ℝ, |δ| ≤ 1 + ε → 0 ≤ (0 + δ) + 1 := by
  rw [all_jumps_iff (by linarith : 0 ≤ 1 + ε)]
  linarith

theorem tight : ∀ δ : ℝ, |δ| ≤ 1 → 0 ≤ (0 + δ) + 1 :=
  (all_jumps_iff zero_le_one _ _).mpr (by norm_num)

def A : Model := ⟨1, one_pos, fun _ ↦ 1, 1, 0, 0⟩
def x (_ : ℝ) : Reading := ⟨1, 1, 0, 0, 0⟩

theorem stationary : Follows A 1 x (Icc 0 1) := by
  constructor <;> intro t _ <;> norm_num [A, Model.speedDrift, x] <;>
    exact (hasDerivAt_const t _).hasDerivWithinAt

theorem floor_conservative :
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ A.row (x t) 1) ∧
    Real.exp (-(1 - 0)) * (A.rate (x 0) + (x 0).gap) < 1 ∧
    (∀ δ : ℝ, |δ| ≤ 1 → 0 ≤ (A.rate (x 1) + δ) + (x 1).gap) := by
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ A.row (x t) 1 := by
    intro t _
    norm_num [Model.row, Model.second, Model.rate, x, A, Reading.gap]
  refine ⟨hr, ?_, (all_jumps_iff zero_le_one _ _).mpr ?_⟩
  · norm_num [Model.rate, x, A, Reading.gap, Real.exp_lt_one_iff]
  · norm_num [Model.rate, x, A, Reading.gap]

end

end GapJump
