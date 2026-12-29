module

import all Tests.SignPlant
import ILeanSafeAutonomyCBF.EventDriven.Network
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A certified restart at the zero of the first input column

Use the physical trajectory of counterexample 164. Both columns stay in
the robust row. Only the second column participates in the sign guard.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open Counterexamples.RestartSign

namespace SignBoundsTests

noncomputable section

abbrev PairState := E × E

def cell : Cell PairState (Bool ⊕ Bool) :=
  ⟨axes, univ, p 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, g⟩

def envelope : Envelope Bool :=
  ⟨-3, 94, -5, fun j ↦ if j then 1 else -3, fun j ↦ if j then 1 else 3⟩

/-- The reconstructed state can move by the sum of the two radii. -/
theorem reconstruction {z : PairState × PairState × PairState} (hz : z ∈ cell.points)
    (i : Bool ⊕ Bool) : |axes i (z.1 + z.2.1)| ≤ 3 := by
  have hy := (mem_modelBox_iff.mp hz.1).2 i
  change |axes i (z.1 - p 1)| ≤ 2 at hy
  rw [show p 1 = 0 by norm_num [p, x, y], sub_zero] at hy
  rw [map_add]
  exact (abs_add_le _ _).trans ((add_le_add hy (hz.2.1 i)).trans (by norm_num [cell]))

/-- Drift ≥ -3, barrier ≥ 94 and the directional velocity error ≥ -5. -/
theorem base_bound (z : PairState × PairState × PairState) (hz : z ∈ cell.points) :
    86 ≤ cell.base A id z := by
  have hq : |(z.1 + z.2.1).1.1| ≤ 3 := reconstruction hz (.inl false)
  have hr : |(z.1 + z.2.1).1.2| ≤ 3 := reconstruction hz (.inl true)
  have hy : |(z.1 + z.2.1).2.1| ≤ 3 := reconstruction hz (.inr false)
  have hdq : |z.2.2.1.1| ≤ 1 := hz.2.2.2 (.inl false)
  have hdr : |z.2.2.1.2| ≤ 1 := hz.2.2.2 (.inl true)
  have hdy : |z.2.2.2.1| ≤ 1 := hz.2.2.2 (.inr false)
  have hprod : |(z.1 + z.2.1).1.1 * z.2.2.1.1| ≤ 3 := by
    rw [abs_mul]
    exact (mul_le_mul hq hdq (abs_nonneg _) (by norm_num)).trans (by norm_num)
  simp only [Cell.base, Cell.drift, Cell.comparison, Cell.noise, cell, derivative, id_eq]
  change 86 ≤ ((z.1 + z.2.1).1.1 * 1 + 0 - 0) + g (z.1 + z.2.1) +
    ((z.1 + z.2.1).1.1 * z.2.2.1.1 + z.2.2.1.2 - z.2.2.2.1)
  unfold g
  linarith only [(abs_le.mp hq).1, (abs_le.mp hr).1, (abs_le.mp hy).2,
    (abs_le.mp hprod).1, (abs_le.mp hdr).1, (abs_le.mp hdy).2,
    sq_nonneg (z.1 + z.2.1).1.1]

theorem cell_columns (z : PairState × PairState × PairState) :
    cell.col A (dir false) z = (z.1 + z.2.1).1.1 ∧ cell.col A (dir true) z = 1 := by
  norm_num [Cell.col, cell, derivative, dir, A]

/-- Coefficient bounds over the whole cell, including both signs of the first column. -/
theorem certified : Bound cell A id dir envelope 86 := by
  refine ⟨base_bound, ?_, ?_⟩
  · rintro z hz (_ | _)
    · rw [(cell_columns z).1]
      exact (abs_le.mp (reconstruction hz (.inl false))).1
    · exact (cell_columns z).2.ge
  · rintro z hz (_ | _)
    · rw [(cell_columns z).1]
      exact (abs_le.mp (reconstruction hz (.inl false))).2
    · exact (cell_columns z).2.le

/-- The row uses both endpoints according to the sign of the trial command.
Only zero is actually applied on the trajectory. -/
theorem two_sided :
    Robust.robustRow 86 envelope.lo envelope.hi (fun i ↦ if i then 0 else 1) = 83 ∧
    Robust.robustRow 86 envelope.lo envelope.hi (fun i ↦ if i then 0 else -1) = 83 ∧
    Robust.robustRow 86 envelope.lo envelope.hi (fun _ ↦ 0) = 86 := by
  norm_num [Robust.robustRow, Fintype.sum_bool, Robust.signedTerm, envelope]

theorem zero_command : command dir (fun _ ↦ 0) = 0 := by simp [command]

def pieceAt (b : ℝ) : LowPiece (Bool ⊕ Bool) Bool (field A) g p 1 (Icc 1 b) where
  y := p
  A := A
  C := cell
  α := id
  dir := dir
  u := fun _ ↦ 0
  R := envelope
  j := 86
  D := univ
  out := rfl
  bound := certified
  row := by rw [two_sided.2.2]; norm_num
  zero := rfl
  center := rfl
  degree := degree
  plant := fun _ _ ↦ mem_univ _
  model := fun _ _ ↦ mem_univ _
  run := by
    rw [zero_command]
    exact ⟨fun t _ ↦ run.admissible t (mem_univ _),
      fun t _ ↦ (run.plant t (mem_univ _)).mono (subset_univ _),
      fun t _ ↦ (run.model t (mem_univ _)).mono (subset_univ _)⟩
  velocity := by
    simp only [dynamics]
    exact continuousOn_const
  inside := by
    rw [zero_command]
    norm_num [cell, observe, Monitor.Inside, stateError, errorRate]

theorem controlled (b : ℝ) : command (pieceAt b).dir (pieceAt b).u = 0 := zero_command

theorem split_monitor (b : ℝ) : (pieceAt b).monitor = (ego 1).pair (neighbor 1) := by
  rw [LowPiece.monitor, controlled]
  exact split_obs 1

theorem pair_columns (b t : ℝ) :
    (pieceAt b).egoColumn false t = t - 1 ∧ (pieceAt b).egoColumn true t = 1 :=
  columns t

theorem initial : 0 ≤ g (p 1) := by norm_num [g, p, x, y]

theorem second_dwell :
    ColumnDwell (fun _ : Unit ↦ (pieceAt 3).egoColumn true) 1 3 1 1 := by
  rw [show (pieceAt 3).egoColumn true = fun _ ↦ 1 from funext fun t ↦ (pair_columns 3 t).2]
  exact ⟨fun _ ↦ continuousOn_const, fun _ ↦ by norm_num,
    fun _ _ ht ↦ by simpa using sub_nonneg.mpr ht.1⟩

theorem first_contact : FirstAfter (pieceAt 3).monitor.Hit 1 3 := by
  have h := first_six 1
  rw [show (1 : ℝ) + 2 = 3 by norm_num] at h
  rw [split_monitor]
  simpa only [FirstAfter, Monitor.pair_hit] using h

/-- The omitted column leaves zero immediately. The second remains one,
so the update now occurs at the displacement face. -/
theorem second_first : FirstAfter
    (seven (ego 1) (fun _ : Unit ↦ neighbor 1) (fun _ : Unit ↦ (pieceAt 3).egoColumn true) 1)
    1 3 := by
  have eq : seven (ego 1) (fun _ : Unit ↦ neighbor 1)
      (fun _ : Unit ↦ (pieceAt 3).egoColumn true) 1 = (pieceAt 3).monitor.Hit := by
    funext t
    rw [split_monitor, seven_eq_race]
    simp [race, switches, SignEvent.Changed, (pair_columns 3 _).2]
  rw [eq]
  exact first_contact

/-- The actual held command gives safety and the physical residual on the closed hold. -/
theorem restart_safe : ∀ t ∈ Icc (1 : ℝ) 3,
    0 ≤ g (p t) ∧ 0 ≤ rate (field A) g (p t) 0 + g (p t) := by
  have h := (pieceAt 3).contact first_contact initial
  rw [controlled] at h
  exact h

/-- Both first-column endpoints are attained. In particular the zero
coefficient at the center is not a bound on either side. -/
theorem first_extrema :
    IsLeast (cell.col A (dir false) '' cell.points) (-3) ∧
    IsGreatest (cell.col A (dir false) '' cell.points) 3 := by
  let endpoint (v : ℝ) : PairState × PairState × PairState :=
    (((2 * v, 0), 0), ((v, 0), 0), 0)
  refine ⟨⟨⟨endpoint (-1), ?_, ?_⟩, ?_⟩, ⟨⟨endpoint 1, ?_, ?_⟩, ?_⟩⟩
  · norm_num [endpoint, Cell.points, cell, modelBox, g, p, x, y, Sum.forall,
      Bool.forall_bool, axes, coord]
  · rw [(cell_columns _).1]
    norm_num [endpoint]
  · rintro _ ⟨z, hz, rfl⟩
    exact certified.lo z hz false
  · norm_num [endpoint, Cell.points, cell, modelBox, g, p, x, y, Sum.forall,
      Bool.forall_bool, axes, coord]
  · rw [(cell_columns _).1]
    norm_num [endpoint]
  · rintro _ ⟨z, hz, rfl⟩
    exact certified.hi z hz false

end

end SignBoundsTests
