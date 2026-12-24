module

import ILeanSafeAutonomyCBF.Adaptive.WeightedChain
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-! # Boundary cases of the weighted comparison in Theorem 6.1 -/

open Set SafeAutonomyCBF.PACBF

namespace PACBFWeightTests

noncomputable section

/-- The scalar chain at order zero makes no assertion about the plant. -/
example (y dy p α : ℕ → ℝ → ℝ) (a b : ℝ) (htop : ∀ t ∈ Icc a b, 0 ≤ y 0 t) :
    ∀ j < 0, ∀ t ∈ Icc a b, 0 ≤ y (j : ℕ) t :=
  weightedChain_nonneg (dy := dy) (p := p) (α := α) (y := y)
    (fun _ h ↦ by omega) (fun _ h ↦ by omega) (fun _ h ↦ by omega)
    (fun _ h ↦ by omega) (fun _ h ↦ by omega) htop

/-- A zero final weight permits a zero initial value and positive slope. -/
example (b : ℝ) : ∀ t ∈ Icc (0 : ℝ) b, 0 ≤ t :=
  weighted_nonneg (y := id) (dy := fun _ ↦ 1) (p := fun _ ↦ 0) (α := id) le_rfl
    (fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt)
    (fun _ h ↦ h.le) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)

/-- The positive phase is the entire half-open time interval [1,2). -/
def pulse (t : ℝ) : ℝ := if 1 ≤ t ∧ t < 2 then 1 else 0

theorem pulse_nonneg (t : ℝ) : 0 ≤ pulse t := by
  unfold pulse
  split <;> simp

example : pulse 0 = 0 ∧ pulse 1 = 1 ∧ pulse 2 = 0 := by
  norm_num [pulse]

def levels : ℕ → ℝ → ℝ
  | 0 => fun t ↦ Real.exp (-t) + 1
  | 1 => fun _ ↦ 1
  | _ + 2 => pulse

def slopes : ℕ → ℝ → ℝ
  | 0 => fun t ↦ -Real.exp (-t)
  | _ + 1 => fun _ ↦ 0

def weights : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | _ + 1 => pulse

/-- The first level decreases, the next is constant, and the last
weight switches twice. No derivative of the pulse is available. -/
theorem pulse_chain (b : ℝ) :
    ∀ j < 2, ∀ t ∈ Icc 0 b, 0 ≤ levels j t := by
  refine weightedChain_nonneg (dy := slopes) (p := weights) (α := fun _ ↦ id)
    ?_ ?_ (fun _ _ _ h ↦ h.le) ?_ ?_ (fun t _ ↦ pulse_nonneg t)
  · intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [levels]
  · intro j hj t _
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simpa [levels, slopes] using!
        (((hasDerivAt_id' t).neg.exp.add_const 1).hasDerivWithinAt (s := Icc 0 b))
    · exact (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt
  · intro j hj t _
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact zero_le_one
    · exact pulse_nonneg t
  · intro j hj t _
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      simp [levels, weights, slopes]

end

end PACBFWeightTests
