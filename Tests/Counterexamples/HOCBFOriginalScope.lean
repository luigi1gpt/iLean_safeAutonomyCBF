module

import all Tests.Counterexamples.HOCBF

/-! # Scope of counterexample 37

The original path passes the printed test for all time. The solution from
(1, −4) fails it for every positive time, while the one from (1, −3)
starts strictly inside both constraints and fails the test at t = 1.
-/

open Set SafeAutonomyCBF

namespace HOCBFCounterexample

noncomputable section

def otherPath (v t : ℝ) : ℝ × ℝ := (1 + t * v, v)

theorem other_solution (v : ℝ) : IsSolutionFrom (sys.closedLoop feedback) (otherPath v) 0 := by
  intro t _
  rw [field_eq]
  simpa [otherPath] using! ((((hasDerivAt_id' t).mul_const v).const_add 1).prodMk
    (hasDerivAt_const t v)).hasDerivWithinAt (s := Ici 0)

theorem other_initial (v : ℝ) :
    b (0, otherPath v 0) = 3 ∧ sys.hocbfPsi b gains 1 (0, otherPath v 0) = 4 + v := by
  rw [psi_one]
  norm_num [otherPath, first, db, b]
  ring

theorem other_book_value (t : ℝ) :
    sys.bookValue b gains 2 (t, otherPath (-4) t) (feedback (t, otherPath (-4) t)) =
      -12 * t * Real.exp t - t := by
  rw [book_value]
  simp only [otherPath, feedback, first, db, b]
  ring

theorem other_fails_book {t : ℝ} (ht : 0 < t) :
    feedback (t, otherPath (-4) t) ∉ sys.bookInputs b gains 2 (t, otherPath (-4) t) := by
  intro h
  have hv := h.2
  rw [other_book_value] at hv
  linarith [mul_pos ht (Real.exp_pos t)]

theorem not_all_solutions :
    ¬ (∀ x, IsSolutionFrom (sys.closedLoop feedback) x 0 →
      x 0 ∈ sys.hocbfRegion b gains 2 0 →
      ∀ t ≥ 0, feedback (t, x t) ∈ sys.bookInputs b gains 2 (t, x t)) := by
  intro h
  have hz : otherPath (-4) 0 ∈ sys.hocbfRegion b gains 2 0 := by
    rw [mem_iff, ← psi_one, (other_initial (-4)).1, (other_initial (-4)).2]
    norm_num
  exact other_fails_book zero_lt_one (h _ (other_solution (-4)) hz 1 zero_le_one)

/-- The failure of the universal test does not rely on starting on the boundary. -/
theorem strict_start_failure :
    0 < b (0, otherPath (-3) 0) ∧ 0 < sys.hocbfPsi b gains 1 (0, otherPath (-3) 0) ∧
    feedback (1, otherPath (-3) 1) ∉ sys.bookInputs b gains 2 (1, otherPath (-3) 1) := by
  rw [(other_initial (-3)).1, (other_initial (-3)).2]
  refine ⟨by norm_num, by norm_num, fun h ↦ ?_⟩
  have hv := h.2
  rw [book_value] at hv
  simp only [otherPath, feedback, first, db, b] at hv
  linarith [Real.exp_pos 1]

end
end HOCBFCounterexample
