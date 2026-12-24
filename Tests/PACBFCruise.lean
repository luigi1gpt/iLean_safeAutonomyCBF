module

import Examples.PACBFCruise
import Mathlib.Tactic.NormNum

/-! # Example 6.1 and boundary checks for the second-order PACBF -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.ACC Examples.ACC.PACBF

namespace PACBFCruise

noncomputable section

/-- The same closing state admits a small penalty in (6.5) even though
its first high-order initial value with that penalty is negative. -/
theorem small_frozen (t : ℝ) :
    (-1 : ℝ) ∈ (sys 1 (-1) 3).hocbfInputs (output 1) (linear (1 / 4)) 2 (t, (2, 2)) ∧
    (2, 2) ∉ (sys 1 (-1) 3).hocbfRegion (output 1) (linear (1 / 4)) 2 t := by
  rw [linear_inputs, linear_region]
  norm_num [mem_Icc, le_min_iff, linearBound, gap, rel]

/-- For positive gap the derivative of p can change acceptance even at
equal speeds. All box and auxiliary rows hold at both evaluations. -/
theorem product_term :
    accepts 1 (-1) 3 1 (1, 2) 1 1 0 1 ∧
    row 1 1 (1, 2) 1 1 0 1 = 0 ∧
    row 1 1 (1, 2) 1 0 0 1 = -1 := by
  norm_num [accepts, mem_Icc, row, level, gap, rel]

/-- With identical base gains, dropping w from w ψ₁ can either admit
an infeasible decision or exclude a feasible decision. Only this literal
specialization is tested, not all possible reparametrizations in (6.13). -/
theorem terminal_weight :
    ¬ accepts 1 (-1) 3 1 (1, 2) 1 1 0 2 ∧
    accepts 1 (-1) 3 1 (1, 2) 1 1 1 2 ∧
    accepts 1 (-1) 3 1 (1, 2) 1 1 2 3 ∧
    ¬ accepts 1 (-1) 3 1 (1, 2) 1 1 1 3 := by
  norm_num [accepts, mem_Icc, row, level, gap, rel]

/-- The weights p(t) = w(t) = t start at zero, then become positive.
Both acceleration and relative velocity vanish, while p' = 1 makes ψ₁
increase. The supplied trajectory and inequalities hold on every horizon. -/
theorem moving (d : ℝ) :
    let x : ℝ → ℝ × ℝ := fun _ ↦ (1, 2)
    let k : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
    IsSolutionOn ((sys 1 (-1) 3).closedLoop k) x (Icc 0 d) ∧
    (∀ t ∈ Icc 0 d, accepts 1 (-1) 3 1 (x t) t 1 t (k (t, x t))) ∧
    ∀ t ∈ Icc 0 d, 0 ≤ t ∧ 0 ≤ level 1 1 (x t) t ∧ 1 ≤ (x t).2 := by
  intro x k
  have hx : IsSolutionOn ((sys 1 (-1) 3).closedLoop k) x (Icc 0 d) := by
    intro t _
    rw [dynamics, show rel 1 (x t) = 0 by norm_num [x, rel]]
    exact (hasDerivAt_const t ((1, 2) : ℝ × ℝ)).hasDerivWithinAt
  have hu : ∀ t ∈ Icc 0 d, accepts 1 (-1) 3 1 (x t) t 1 t (k (t, x t)) := by
    intro t ht
    refine ⟨by norm_num [k, mem_Icc], add_nonneg zero_le_one ht.1, ht.1, ?_⟩
    norm_num [x, k, row, level, gap, rel]
    exact add_nonneg zero_le_one (mul_self_nonneg _)
  refine ⟨hx, hu, ?_⟩
  exact safe_on (p := id) (ν := fun _ ↦ 1) (w := id) hx
    (fun t _ ↦ hasDerivWithinAt_id t _) le_rfl (by norm_num [x])
    (by norm_num [level, x, gap, rel]) hu

end

end PACBFCruise
