module

import Examples.ACCInterval
import Examples.ACCTable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Figs. 4.5–4.7: with and without the additional row

Removing the speed derivative row changes no other row or cost.
At a fixed state, adding the row cannot restore feasibility. Its effect
on future states depends on the decisions actually executed.
-/

open Set SafeAutonomyCBF
open Examples.ACC (gap rel)
open Examples.ACCResistance

namespace ACCVariants

noncomputable section

variable (A : Model) (p q vd ε w : ℝ) (hw : 0 ≤ w) (x : ℝ × ℝ)

def baseline : PointProblem ℝ :=
  { A.program p q vd ε w hw x with
    hard := {u | u ∈ A.system.inputs ∧ u / A.mass ≤ A.cap p q x} }

theorem remove_row (z : ℝ × ℝ) (h : (A.program p q vd ε w hw x).Feasible z) :
    (baseline A p q vd ε w hw x).Feasible z ∧
      (baseline A p q vd ε w hw x).cost z = (A.program p q vd ε w hw x).cost z :=
  ⟨⟨⟨h.1.1, h.1.2.1⟩, h.2⟩, rfl⟩

theorem baseline_iff (hv : 0 < x.1) :
    (baseline A p q vd ε w hw x).IsFeasible ↔ 0 ≤ A.margin p q x := by
  rw [PointProblem.isFeasible_iff, A.margin_iff p q 0 hv]
  exact ⟨fun ⟨u, hu, hh⟩ ↦ ⟨u, hu, (A.acceleration_iff p q 0 hv u).mpr hh⟩,
    fun ⟨u, hu, hh⟩ ↦ ⟨u, hu, (A.acceleration_iff p q 0 hv u).mp hh⟩⟩

theorem same_feasibility (hp : 0 < p) (hq : 0 < q) (hv : 0 < x.1)
    (hs : x.1 ≤ A.speedLimit p q) :
    (A.program p q vd ε w hw x).IsFeasible ↔ (baseline A p q vd ε w hw x).IsFeasible :=
  (A.program_iff p q vd ε w hw hp hq hv hs).trans (baseline_iff A p q vd ε w hw x hv).symm

/-- Below the cap, maximum propulsion can still be removed from the
feasible decision set. The baseline and amended QP both have solutions. -/
theorem clips :
    let y : ℝ × ℝ := (19, 100)
    let z : ℝ × ℝ := (table.upper, 300)
    y.1 < table.speedLimit 1 2 ∧
    (baseline table 1 2 24 10 1 zero_le_one y).Feasible z ∧
    ¬ (table.program 1 2 24 10 1 zero_le_one y).Feasible z ∧
    (table.program 1 2 24 10 1 zero_le_one y).IsFeasible := by
  let y : ℝ × ℝ := (19, 100)
  have hs : y.1 < table.speedLimit 1 2 := by norm_num [y, table, Model.speedLimit]
  have h : (baseline table 1 2 24 10 1 zero_le_one y).Feasible (table.upper, 300) := by
    refine ⟨⟨⟨table.ordered, le_rfl⟩, ?_⟩, ?_⟩ <;>
      norm_num [baseline, Model.program, Model.cap, Model.soft, Model.acceleration, Model.upper,
        Model.resistance, Real.sign_of_pos, table, rel, gap, y]
  refine ⟨hs, h, fun he ↦ ?_, (same_feasibility table 1 2 24 10 1 zero_le_one y one_pos
    zero_lt_two (by norm_num [y]) hs.le).mpr ⟨_, h⟩⟩
  have hc := he.1.2.2
  norm_num [Model.candidate, Model.resistance, Real.sign_of_pos, ratio, Model.upper,
    table, rel] at hc

/-- Above the cap the new row can itself empty an otherwise feasible QP. -/
theorem empties :
    let y : ℝ × ℝ := (24, 100)
    table.speedLimit 1 2 < y.1 ∧
    (baseline table 1 2 24 10 1 zero_le_one y).IsFeasible ∧
    ¬ (table.program 1 2 24 10 1 zero_le_one y).IsFeasible := by
  refine ⟨by norm_num [table, Model.speedLimit], ?_, ?_⟩
  · rw [baseline_iff _ _ _ _ _ _ _ _ (by norm_num)]
    norm_num [Model.margin, Model.cap, Model.resistance, Real.sign_of_pos, table, rel, gap]
  · rw [table.feasible_iff_lower _ _ _ _ _ _ _ one_pos zero_lt_two]
    intro h
    have hc := h.2.2
    norm_num [Model.candidate, Model.resistance, Real.sign_of_pos, ratio, Model.lower,
      table, rel] at hc

end
end ACCVariants
