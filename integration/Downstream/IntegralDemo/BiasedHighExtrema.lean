module

public import IntegralDemo.HighExtrema
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uniform lower bounds for the biased double integrator

Keep the position output, linear gains and model of HighHold. Change the
center and the monitor radii for a nonzero acceleration mismatch. The new
bounds are obtained without assuming positivity of either lower level.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven IntegralDemo.HighHold

namespace IntegralDemo.BiasedHigh

@[expose] public noncomputable section

def box := InputBox.scalar (-1) 1

def Q : HighData E ℝ Bool Unit 2 :=
  { P with
    A := { S with inputs := box.inputs, closed_inputs := box.isClosed_inputs }
    center := (3, 0)
    w := fun _ ↦ 1 / 4
    s := fun _ ↦ 1 / 4
    v := fun k i ↦ if k = 1 ∧ i = false then 1 / 8 else 1 / 4 }

def B : Envelope Unit := ⟨0, 17 / 8, -(1 / 4), fun _ ↦ 1, fun _ ↦ 1⟩

/-- A common minimizer in the independent search box. No reachability
or dynamic compatibility of its independent slots is needed. -/
def corner : J × E :=
  (((11 / 4, -(1 / 4)), fun i ↦ if i.val = 0 then (-(1 / 4), 0) else (-(1 / 8), 0)),
    (-(1 / 4), 0))

theorem corner_mem : corner ∈ Q.points := by
  refine ⟨⟨mem_univ _, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _) <;> norm_num [Q, P, coord, corner]
  · rintro (_ | _) <;> norm_num [Q, P, coord, corner, errorZero]
  · intro k hk
    obtain rfl : k = 1 := by omega
    rintro (_ | _) <;> norm_num [Q, P, coord, corner]
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals norm_num [Q, P, base, upper, corner]
  · rintro (_ | _) <;> norm_num [Q, P, coord, corner]

/-- These estimates only use the independent sensor bounds. -/
theorem monitor_bounds {q : J × E} (hq : q ∈ Q.monitorBox) :
    5 / 2 ≤ base q.1 ∧ -(3 / 8) ≤ Q.remainder q ∧ 17 / 8 ≤ upper q.1 := by
  have hp : 3 - 1 / 4 ≤ q.1.1.1 := (hq.1.2 false).1
  have he : -(1 / 4) ≤ (q.1.2 0).1 := (abs_le.mp (hq.2.1 false)).1
  have hv : 0 - 1 / 4 ≤ q.1.1.2 := (hq.1.2 true).1
  have hd : -(1 / 8) ≤ (q.1.2 1).1 := (abs_le.mp (hq.2.2.1 1 (by decide) false)).1
  change _ ∧ -(3 / 8) ≤ P.remainder q ∧ _
  rw [remainder_value]
  unfold upper base
  constructor
  · linarith
  · constructor <;> linarith

theorem exact_bounds : HighExact Q B (-(3 / 8)) := by
  refine ⟨⟨⟨_, corner_mem, frozen _⟩, ?_⟩, ⟨⟨_, corner_mem, ?_⟩, ?_⟩,
    ⟨⟨_, corner_mem, highest_term _⟩, ?_⟩, ⟨⟨_, corner_mem, ?_⟩, ?_⟩,
    fun i ↦ ⟨⟨_, corner_mem, column i _⟩, ?_⟩,
    fun i ↦ ⟨⟨_, corner_mem, column i _⟩, ?_⟩⟩
  · rintro _ ⟨q, _, rfl⟩
    exact (frozen q).ge
  · norm_num [HighData.comparison, B, Q, P, base, upper, corner]
  · rintro _ ⟨q, hq, rfl⟩
    exact (monitor_bounds (HighData.mem_points_iff_box_safe.mp hq).1).2.2
  · rintro _ ⟨q, hq, rfl⟩
    change -(1 / 4) ≤ P.noise q
    rw [highest_term]
    exact (abs_le.mp (hq.2.2.2.2 false)).1
  · change P.remainder corner = _
    rw [remainder_value]
    norm_num [corner]
  · rintro _ ⟨q, hq, rfl⟩
    exact (monitor_bounds (HighData.mem_points_iff_box_safe.mp hq).1).2.1
  · rintro _ ⟨q, _, rfl⟩
    exact (column i q).ge
  · rintro _ ⟨q, _, rfl⟩
    exact (column i q).le

theorem row_value (u : ℝ) :
    (B.withRemainder (-(3 / 8))).row (fun _ ↦ u) = u + 3 / 2 := by
  simp [Envelope.withRemainder, B, Envelope.row, Robust.robustRow, Robust.signedTerm]
  ring

theorem zero_row : 0 ≤ (B.withRemainder (-(3 / 8))).row (fun _ ↦ 0) := by
  rw [row_value]
  norm_num

end

end IntegralDemo.BiasedHigh
