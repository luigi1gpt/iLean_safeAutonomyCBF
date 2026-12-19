module

import Examples.ACCStoppingHold
import Examples.ACCMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 80: loss of feasibility after one optimal force hold

The only barrier in this QP is (4.38). The start is a diagnostic state,
not a claim about the particular initial conditions of the plotted run.
-/

open Set SafeAutonomyCBF
open Examples.ACC (gap rel)
open Examples.ACCResistance Examples.ACCResistance.Stopping

namespace Counterexamples.ACCStoppingHold

noncomputable section

variable {y : ℝ → ℝ × ℝ}

theorem lost (hi : y 0 = start)
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ table.upper) y (Icc 0 step)) :
    table.stopping (y step) < -0.014 := by
  obtain ⟨hw, _, _, hb, _⟩ := push_end hi hy
  have hs := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 0.39) (by linarith only [hw])).mpr hw
  rw [Model.stopping, rel, ← neg_sub (y step).1 table.vp, neg_sq,
    show 2 * (table.cd * table.gravity) = 7.848 by norm_num [table]]
  linarith only [hs, hb]

/-- This upper bound covers every legal force, including maximum braking. -/
theorem conflict (hi : y 0 = start)
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ table.upper) y (Icc 0 step))
    (u : ℝ) (hu : u ∈ table.system.inputs) :
    table.system.cbfValue table.stopping (fun s ↦ 2 * s) (y step) u < -0.019 := by
  obtain ⟨hl, hh, _, _, hr⟩ := push_end hi hy
  have hw : 0 ≤ (y step).1 - table.vp := by linarith only [hl]
  have hv : 0 < (y step).1 := by linarith only [hl, table.lead_nonneg]
  have hd : table.cd * table.gravity = 3.924 := by norm_num [table]
  have h₁ := mul_nonneg hw (show 0 ≤ 3.924 + u / table.mass by
    linarith only [hd, ((table.force_iff u).mp hu).1])
  have h₂ := mul_le_mul hh hr.le (div_pos (table.resistance_pos hv) table.mass_pos).le
    (by norm_num : (0 : ℝ) ≤ 0.41)
  rw [table.stopping_value hv, rel, hd]
  rw [div_mul_eq_mul_div, ← lt_sub_iff_add_lt, div_lt_iff₀ (by norm_num : (0 : ℝ) < 3.924)]
  linarith only [h₁, h₂, lost hi hy]

theorem infeasible (hi : y 0 = start)
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ table.upper) y (Icc 0 step)) :
    ¬ (qp (y step)).IsFeasible := by
  rw [feasible_iff]
  rintro ⟨u, hu, hrow⟩
  linarith only [conflict hi hy u hu, hrow]

/-- A real segment exists. Every execution of the unique optimizer preserves
the ordinary gap, loses the squared margin and leaves no next QP solution. -/
theorem counterexample80 :
    0 < table.stopping start ∧
    0.03 < table.system.cbfValue table.stopping (fun s ↦ 2 * s) start table.upper ∧
    (∀ z, (qp start).IsOptimal z ↔ z = decision) ∧
    (∃ r, r 0 = start ∧
      IsSolutionOn (table.system.closedLoop fun _ ↦ decision.1) r (Icc 0 step)) ∧
    ∀ z, (qp start).IsOptimal z → ∀ r, r 0 = start →
      IsSolutionOn (table.system.closedLoop fun _ ↦ z.1) r (Icc 0 step) →
      (∀ t ∈ Icc 0 step, 0.004 ≤ gap table.l₀ (r t)) ∧
      table.stopping (r step) < -0.014 ∧
      (∀ u ∈ table.system.inputs,
        table.system.cbfValue table.stopping (fun s ↦ 2 * s) (r step) u < -0.019) ∧
      ¬ (qp (r step)).IsFeasible := by
  refine ⟨start_safe, start_row, optimal_iff, push_exists, ?_⟩
  intro z ho r hi hy
  rw [(optimal_iff z).mp ho] at hy
  exact ⟨push_gap hi hy, lost hi hy, conflict hi hy, infeasible hi hy⟩

end

end Counterexamples.ACCStoppingHold
