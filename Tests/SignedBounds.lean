module

import ILeanSafeAutonomyCBF.Robust.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Signed bounds, their linear formulation, and conservatism -/

open SafeAutonomyCBF.Robust

namespace SignedBoundsTests

noncomputable section

theorem sign_cases :
    signedTerm (-2) 3 1 = -2 ∧ signedTerm (-2) 3 (-2) = -6 ∧
    signedTerm (-2) 3 0 = 0 := by
  refine ⟨?_, ?_, signedTerm_zero _ _⟩ <;> norm_num [signedTerm]

/-- Using the lower coefficient for a negative command can accept an unsafe row. -/
theorem wrong_sign :
    0 ≤ (2 : ℝ) + 1 * (-2) ∧ 2 + 3 * (-2 : ℝ) < 0 ∧ 2 + signedTerm 1 3 (-2) = -4 := by
  norm_num [signedTerm]

def lower (_ : Bool) : ℝ := -2
def upper (_ : Bool) : ℝ := 3
def mixed (i : Bool) : ℝ := if i then 1 else -2

theorem ordered (i : Bool) : lower i ≤ upper i := by
  norm_num [lower, upper]

/-- Sharp feasibility threshold for two simultaneous commands of opposite signs. -/
theorem mixed_lift (a : ℝ) :
    (∃ r, lift a lower upper mixed r) ↔ 8 ≤ a := by
  rw [← robustRow_nonneg_iff ordered]
  norm_num [robustRow, Fintype.sum_bool, mixed, signedTerm, lower, upper]

theorem mixed_box :
    ∀ g : Bool → ℝ, (∀ i, lower i ≤ g i) → (∀ i, g i ≤ upper i) →
      0 ≤ 8 + ∑ i, g i * mixed i :=
  (robustRow_nonneg_iff_forall ordered).mp
    ((robustRow_nonneg_iff ordered).mpr ((mixed_lift 8).mpr le_rfl))

def coupled (t : ℝ) (i : Bool) := if i then t else 1 - t

/-- Both coefficients range over [0,1], yet no common parameter attains (0,0).
The true worst row is zero while the independent box gives −1. -/
theorem conservative_box :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (∀ i, 0 ≤ coupled t i ∧ coupled t i ≤ 1) ∧
      -1 + ∑ i, coupled t i * 1 = 0) ∧
    robustRow (-1) (fun _ : Bool ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) = -1 := by
  constructor
  · intro t ht h1
    constructor
    · intro i
      cases i
      · exact ⟨sub_nonneg.mpr h1, sub_le_self _ ht⟩
      · exact ⟨ht, h1⟩
    · rw [Fintype.sum_bool]
      simp [coupled]
  · norm_num [robustRow, Fintype.sum_bool, signedTerm]

end

end SignedBoundsTests
