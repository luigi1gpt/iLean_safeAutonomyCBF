module

import ILeanSafeAutonomyCBF.EventDriven.HighBoundary
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Boundary entry and the role of an intermediate initial condition -/

open Set SafeAutonomyCBF.EventDriven

namespace HighBoundaryTests

noncomputable section

/-- Start with t² + d t and use the identity gain at every level. -/
def level (d : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  match i with
  | 0 => t ^ 2 + d * t
  | 1 => t ^ 2 + (2 + d) * t + d
  | 2 => t ^ 2 + (4 + d) * t + (2 + 2 * d)
  | _ => t ^ 2 + (6 + d) * t + (6 + 3 * d)

theorem recursion (d : ℝ) (i : ℕ) (hi : i < 3) (t : ℝ) :
    HasDerivWithinAt (level d i) (level d (i + 1) t - level d i t) (Icc 0 1) t := by
  have h := hasDerivAt_id' t
  have hq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa only [sq, one_mul, mul_one, two_mul] using h.fun_mul h
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · rw [show level d (0 + 1) t - level d 0 t = 2 * t + d * 1 by norm_num [level]; ring]
    exact (hq.fun_add (h.const_mul d)).hasDerivWithinAt
  · rw [show level d (1 + 1) t - level d 1 t = 2 * t + (2 + d) * 1 by norm_num [level]; ring]
    exact ((hq.fun_add (h.const_mul (2 + d))).add_const d).hasDerivWithinAt
  · rw [show level d (2 + 1) t - level d 2 t = 2 * t + (4 + d) * 1 by norm_num [level]; ring]
    exact ((hq.fun_add (h.const_mul (4 + d))).add_const (2 + 2 * d)).hasDerivWithinAt

/-- Both constrained levels start at zero. Strict boundary entry propagates
from the second output to the first level and then to the physical output. -/
theorem two_levels : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i < 2, 0 ≤ level 0 i t := by
  refine high_chain_nonneg (α := fun _ ↦ id) (by decide)
    (fun i hi t _ ↦ recursion 0 i (by omega) t) ?_ (fun _ _ _ hr ↦ hr.le) rfl ?_
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> norm_num [level]
  · intro t ht _ _
    simp only [level]
    nlinarith [ht.1, sq_nonneg t]

/-- Even positive forcing on the entire interval cannot replace the missing
middle initial value. The physical output becomes negative at time 1/2. -/
theorem missing_middle :
    (∀ i < 3, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (level (-1) i) (level (-1) (i + 1) t - level (-1) i t) (Icc 0 1) t) ∧
    level (-1) 0 0 = 0 ∧ level (-1) 1 0 = -1 ∧ level (-1) 2 0 = 0 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < level (-1) 3 t) ∧ level (-1) 0 (1 / 2) = -1 / 4 := by
  refine ⟨fun i hi t _ ↦ recursion (-1) i hi t, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [level]
  · norm_num [level]
  · norm_num [level]
  · intro t ht
    simp only [level]
    nlinarith [ht.1, sq_nonneg t]
  · norm_num [level]

end

end HighBoundaryTests
