module

import ILeanSafeAutonomyCBF.EventDriven.StrictBoundary
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-! # Scope tests for strict boundary entry in §7.2.1 -/

open Set SafeAutonomyCBF.EventDriven

namespace StrictBoundaryTests

noncomputable section

/-- The trace enters from zero and returns to zero at the endpoint
with negative derivative. The strict test applies only before the end. -/
example :
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t * (1 - t)) ∧
      HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (-1) 1 := by
  have hd (s : ℝ) := (hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1)
  refine ⟨nonneg_of_strict_boundary (f := fun t ↦ t * (1 - t))
    (continuous_id'.mul (continuous_const.sub continuous_id')).continuousOn
    (by simp) ?_, ?_⟩
  · intro t ht he
    have hzero := (mul_eq_zero.mp he).resolve_right (sub_pos.mpr ht.2).ne'
    subst t
    exact ⟨1, by simpa using! (hd 0).hasDerivWithinAt (s := Icc 0 1), one_pos⟩
  · simpa using! hd 1

def crossing (t : ℝ) := (1 - t) ^ 3

/-- A smooth trace crosses the boundary with zero derivative despite a
strictly safe start. Nonnegativity at every contact does not suffice. -/
example (n) :
    ContDiff ℝ n crossing ∧ 0 < crossing 0 ∧
      (∀ t ∈ Ico (0 : ℝ) 2, crossing t = 0 → HasDerivAt crossing 0 t) ∧
      crossing 2 < 0 := by
  refine ⟨(contDiff_const.sub contDiff_id).pow 3, by norm_num [crossing], ?_,
    by norm_num [crossing]⟩
  intro t _ he
  have ht : t = 1 := (sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)).symm
  subst t
  simpa [crossing] using! (((hasDerivAt_id' (1 : ℝ)).const_sub 1).pow 3)

def row : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ

theorem row_ne : row ≠ 0 := by
  intro he
  exact one_ne_zero (show (1 : ℝ) = 0 from DFunLike.congr_fun he 1)

theorem lower (z : ℝ) (hz : ∀ _ : Bool, |row z| ≤ 1) : -1 ≤ row z :=
  (abs_le.mp (hz true)).1

/-- Repeating the measurement is harmless. -/
example {d : ℝ} (hd : |d| < 1) : -1 < row d :=
  strict_of_box_lower_bound (c := fun _ : Bool ↦ row) (ν := fun _ ↦ 1)
    row_ne (fun _ ↦ hd) lower

/-- At a closed face, even a nonzero functional can attain its lower bound. -/
example : row ≠ 0 ∧ |row (-1)| = 1 ∧
    (∀ z, (∀ _ : Bool, |row z| ≤ 1) → -1 ≤ row z) ∧ ¬ (-1 < row (-1)) :=
  ⟨row_ne, by simp [row], lower, lt_irrefl _⟩

/-- With zero differential the lower bound can be attained strictly inside. -/
example : |row 0| < 1 ∧
    (∀ z, (∀ _ : Bool, |row z| ≤ 1) → 0 ≤ (0 : ℝ →L[ℝ] ℝ) z) ∧
      ¬ (0 < (0 : ℝ →L[ℝ] ℝ) 0) := by
  simp

end

end StrictBoundaryTests
