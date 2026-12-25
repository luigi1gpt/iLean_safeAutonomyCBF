module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Section 6.3.2 from the public library
Both methods accept the same physical path. A hybrid realization uses
a constant positive reserve and a multiplier on the remaining gap.
-/

open Set SafeAutonomyCBF.AdaptiveComparison

namespace IntegralDemo.AdaptiveComparison

noncomputable section

def x (t : ℝ) := 2 - t
def u (_ : ℝ) : ℝ := -1

theorem velocity (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt x (u t) (Icc 0 1) t :=
  ((hasDerivAt_id' t).const_sub 2).hasDerivWithinAt

theorem accepts :
    PenaltyTrace (Icc 0 1) x u ∧ RelaxationTrace (Icc 0 1) x u id id := by
  have h := finite_comparison (x := x) (u := u) (by norm_num [x] : 0 < x 0)
    velocity (continuousOn_const (c := (-1 : ℝ)))
  refine ⟨h.1.mpr ?_, ?_⟩
  · intro t ht
    unfold x
    linarith [ht.2]
  · have hw := (linear_trace_iff (I := Icc 0 1) (x := x) (u := u) 1).mpr
      (fun t ht ↦ ⟨velocity t ht, by unfold x; linarith [ht.2],
        by unfold u x; linarith [ht.2]⟩)
    simp only [one_mul] at hw
    exact hw

theorem hybrid : Hybrid.Execution 1 0 1 x (fun _ ↦ 1 / 2) u (fun _ ↦ 2) (fun _ ↦ 0) := by
  refine ⟨zero_le_one, by norm_num [x], velocity, fun t _ ↦
    (hasDerivAt_const t (1 / 2 : ℝ)).hasDerivWithinAt, ?_⟩
  intro t ht
  unfold Hybrid.Rows x u
  exact ⟨by norm_num, by linarith [ht.2], by norm_num⟩

example : ∀ t ∈ Icc (0 : ℝ) 1, 0 < x t :=
  Hybrid.positive_on hybrid (by norm_num [x]) (by norm_num)

example (m : ℕ) (hm : 0 < m) :
    Module.finrank ℝ ((ℝ × ℝ) × ℝ) < Module.finrank ℝ (PenaltyDecision ℝ m) ↔
      2 ≤ m :=
  (dimension_order ℝ hm).1

end

end IntegralDemo.AdaptiveComparison
