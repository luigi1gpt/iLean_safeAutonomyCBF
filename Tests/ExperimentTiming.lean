module

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Table 5.2: what follows from the reported online times?

All times below are in seconds. The strict upper bound on the CBF time
is kept as an inequality. The additive accounting model is conditional
and does not estimate training cost from the experiment.
-/

namespace ExperimentTiming

/-- Read the column for this experiment, without fixing the unknown CBF time. -/
def Reported (cbf astar rrt : ℝ) : Prop :=
  0 ≤ cbf ∧ cbf < 0.01 ∧ astar = 1.3 ∧ rrt = 0.3

theorem online_order {cbf astar rrt : ℝ} (h : Reported cbf astar rrt) :
    cbf < rrt ∧ rrt < astar := by
  rcases h with ⟨_, h, rfl, rfl⟩
  constructor <;> linarith

/-- One setup cost and n comparable runs, with constant per-run costs. -/
theorem total_lt_iff (setup cbf alt : ℝ) (n : ℕ) :
    setup + n * cbf < n * alt ↔ setup < n * (alt - cbf) := by
  rw [mul_sub, lt_sub_iff_add_lt]

/-- For a positive number of runs, two nonnegative setup costs can induce
opposite total orders with the very same reported online times. -/
theorem order_depends_on_setup {cbf astar rrt : ℝ} (h : Reported cbf astar rrt)
    {n : ℕ} (hn : 0 < n) :
    (∃ setup : ℝ, 0 ≤ setup ∧ setup + n * cbf < n * rrt) ∧
    (∃ setup : ℝ, 0 ≤ setup ∧ n * astar < setup + n * cbf) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨⟨0, le_rfl, ?_⟩, ⟨n * astar + 1, ?_, ?_⟩⟩
  · rw [zero_add]
    exact mul_lt_mul_of_pos_left (online_order h).1 hp
  · have ha : 0 ≤ astar := by rw [h.2.2.1]; norm_num
    exact add_nonneg (mul_nonneg hp.le ha) zero_le_one
  · linarith [mul_nonneg hp.le h.1]

end ExperimentTiming
