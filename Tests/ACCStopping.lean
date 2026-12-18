module

import Examples.ACCStopping
import Examples.ACCTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Figure 4.8: what can conflict with the physical force limits?

These pointwise calculations use Table 4.1. The diagnostic states are
chosen independently and are not claimed to occur in the plotted trace.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)
open Examples.ACCResistance

namespace ACCStoppingTests

noncomputable section

variable {x : ℝ × ℝ}

private theorem drag (hv : 0 < x.1) (hw : x.1 < table.vp) :
    table.resistance x.1 / table.mass ≤ table.cd * table.gravity + table.upper / table.mass := by
  rw [← table.moving_eq hv]
  norm_num [Model.movingResistance, Model.upper, table] at hw ⊢
  nlinarith

/-- On the positive-speed safe set of (4.38), with the slope 2 on page 52,
the braking-distance row alone cannot conflict with the Table 4.1 force box. -/
theorem no_box_conflict (hv : 0 < x.1) (hb : 0 ≤ table.stopping x) :
    (table.system.safeInputs table.stopping (fun s ↦ 2 * s) x).Nonempty :=
  table.stopping_feasible hv hb (drag hv) (by norm_num)

/-- Keeping (4.6) as well, the original safety margin decides the intersection. -/
theorem joint (hv : 0 < x.1) (hb : 0 ≤ table.stopping x) (t : ℝ) :
    (table.system.hocbfInputs (output table.l₀) (gains (1 / 2) 1) 2 (t, x) ∩
      table.system.safeInputs table.stopping (fun s ↦ 2 * s) x).Nonempty ↔
      0 ≤ table.margin (1 / 2) 1 x :=
  table.stopping_joint_of_safe hv hb (drag hv) (by norm_num) zero_lt_one (by norm_num) t

theorem initial_passes :
    0 < table.stopping initial ∧
    (table.system.safeInputs table.stopping (fun s ↦ 2 * s) initial).Nonempty := by
  have h : 0 < table.stopping initial := by
    norm_num [Model.stopping, gap, rel, initial, table]
  exact ⟨h, no_box_conflict (by norm_num [initial]) h.le⟩

/-- With equal speeds and zero excess gap the entire input interval survives,
even though the output fails the relative-degree-one test there. -/
theorem equal_speeds :
    ¬ table.system.HasRelativeDegreeOn table.stopping {(table.vp, table.l₀)} 1 ∧
    table.system.safeInputs table.stopping (fun s ↦ 2 * s) (table.vp, table.l₀) =
      table.system.inputs := by
  refine ⟨by simp [table.stopping_degree_iff], ?_⟩
  have hv : 0 < (table.vp, table.l₀).1 := by norm_num [table]
  ext u
  simp [safeInputs, table.stopping_value hv, Model.stopping, gap, rel]

/-- Being in the stopping set need not make (4.6) feasible. Here even both
high-order initial conditions and the speed cap hold. -/
theorem extra_row (t : ℝ) :
    let y : ℝ × ℝ := (24, 31)
    y ∈ table.system.hocbfRegion (output table.l₀) (gains (1 / 2) 1) 2 t ∧
    y.1 < table.speedLimit (1 / 2) 1 ∧
    0 < table.stopping y ∧
    (table.system.safeInputs table.stopping (fun s ↦ 2 * s) y).Nonempty ∧
    ¬ (table.system.hocbfInputs (output table.l₀) (gains (1 / 2) 1) 2 (t, y) ∩
      table.system.safeInputs table.stopping (fun s ↦ 2 * s) y).Nonempty := by
  let y : ℝ × ℝ := (24, 31)
  have hv : 0 < y.1 := by norm_num [y]
  have hb : 0 < table.stopping y := by norm_num [Model.stopping, y, gap, rel, table]
  refine ⟨?_, ?_, hb, no_box_conflict hv hb.le, ?_⟩
  · rw [table.region_iff]
    norm_num [gap, rel, table]
  · norm_num [Model.speedLimit, table]
  · rw [joint hv hb.le, Model.margin, Model.cap, ← table.moving_eq hv]
    norm_num [Model.movingResistance, table, gap, rel, y]

/-- Outside the stopping set the braking row itself can rule out all forces,
even at a positive speed and a distance above l₀. -/
theorem outside :
    let y : ℝ × ℝ := (24, 20)
    table.l₀ < y.2 ∧ table.stopping y < 0 ∧
    ¬ (table.system.safeInputs table.stopping (fun s ↦ 2 * s) y).Nonempty := by
  let y : ℝ × ℝ := (24, 20)
  have hv : 0 < y.1 := by norm_num [y]
  refine ⟨by norm_num [table], by norm_num [Model.stopping, gap, rel, table], ?_⟩
  rw [table.stopping_feasible_iff, table.stopping_value hv, ← table.moving_eq hv]
  norm_num [Model.stoppingBest, Model.stopping, Model.movingResistance, Model.lower,
    table, gap, rel, y]

end

end ACCStoppingTests
