module

public import IntegralDemo.Held
import all IntegralDemo.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two ways to use the same reserves

On the trajectory from IntegralDemo.Held the main row never decreases on a
piece. The first upper actuator row loses exactly its initial reserve of 1/2.
We read row signs and admissibility directly from the margins and execution.
The two safety theorems independently return membership of the stitched state.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData
open IntegralDemo.Held

namespace IntegralDemo.Margins

@[expose] public noncomputable section

def mainRow (n : ℕ) (t : ℝ) :=
  W.system.hocbfValue (integralOutput id) gains 2 (t, piece n t) (cmd n)

def auxRow (n : ℕ) (j : Unit) (side : Bool) (t : ℝ) :=
  W.aux.hocbfValue (W.bounds.margin j side) (W.bounds.gain j side)
    (W.bounds.order j) (t, (piece n t).2) (cmd n).2

/-- Along each piece the main row is ν + 2z + x. -/
theorem main_value (n : ℕ) (t : ℝ) :
    mainRow n t = (cmd n).2 + 2 * (piece n t).2 + (piece n t).1 :=
  value t _ _ _

/-- The actuator is constrained by z + ν and 1 − z − ν. -/
theorem aux_value_on (n : ℕ) (j : Unit) (side : Bool) (t : ℝ) :
    auxRow n j side t =
      if side then 1 - (piece n t).2 - (cmd n).2 else (piece n t).2 + (cmd n).2 :=
  aux_value t _ _ j side

theorem main_reserve (n : ℕ) :
    0 * (clock.tick (n + 1) - clock.tick n) ≤ mainRow n (clock.tick n) := by
  rw [main_value, zero_mul, tick]
  cases n with
  | zero => norm_num [piece, cmd]
  | succ n =>
    norm_num [piece, cmd]
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem main_loss (n : ℕ) (t : ℝ) (ht : t ∈ Icc (clock.tick n) (clock.tick (n + 1))) :
    mainRow n (clock.tick n) - 0 * (t - clock.tick n) ≤ mainRow n t := by
  rw [zero_mul, sub_zero, main_value, main_value]
  cases n <;> norm_num [piece, cmd, tick] at ht ⊢ <;> linarith [sq_nonneg t]

theorem main_margin (n : ℕ) :
    HasHoldMargin (clock.tick n) (clock.tick (n + 1)) (mainRow n) :=
  ⟨0, le_rfl, main_reserve n, main_loss n⟩

theorem aux_margin (n : ℕ) (j : Unit) (side : Bool) :
    HasHoldMargin (clock.tick n) (clock.tick (n + 1)) (auxRow n j side) := by
  refine ⟨(cmd n).2, ?_, ?_, ?_⟩
  · cases n <;> norm_num [cmd]
  · rw [aux_value_on]
    cases n <;> cases side <;> norm_num [piece, cmd, tick]
  · intro t ht
    rw [aux_value_on, aux_value_on]
    cases n <;> cases side <;> norm_num [piece, cmd, tick] at ht ⊢ <;> linarith

/-- HSD-002 applied independently to the main row. -/
theorem main_nonneg (n : ℕ) (t : ℝ) (ht : t ∈ Icc (clock.tick n) (clock.tick (n + 1))) :
    0 ≤ mainRow n t :=
  (main_margin n).nonneg ht

/-- HSD-002 applied separately to both actuator rows. -/
theorem aux_nonneg (n : ℕ) (j : Unit) (side : Bool) (t : ℝ)
    (ht : t ∈ Icc (clock.tick n) (clock.tick (n + 1))) :
    0 ≤ auxRow n j side t :=
  (aux_margin n j side).nonneg ht

theorem main_inputs (n : ℕ) (t : ℝ) (ht : t ∈ Icc (clock.tick n) (clock.tick (n + 1))) :
    cmd n ∈ W.system.hocbfInputs (integralOutput id) gains 2 (t, piece n t) :=
  ⟨run.inputs n, main_nonneg n t ht⟩

theorem joint_inputs (n : ℕ) (t : ℝ) (ht : t ∈ Icc (clock.tick n) (clock.tick (n + 1))) :
    cmd n ∈ W.inputs id gains 2 (t, piece n t) :=
  ⟨⟨(run.inputs n).1, (run.inputs n).2, fun j side ↦ aux_nonneg n j side t ht⟩,
    main_nonneg n t ht⟩

/-- The same state at t = 1 is tested with each piece's own command. -/
theorem switch_rows :
    piece 0 1 = piece 1 1 ∧ auxRow 0 () true 1 = 0 ∧ auxRow 1 () true 1 = 1 / 2 ∧
    clock.hold cmd 1 = cmd 1 := by
  refine ⟨?_, ?_, ?_, clock.hold_eq cmd (by norm_num [tick])⟩ <;>
    norm_num [aux_value_on, piece, cmd]

theorem covered : clock.Covers (Ici (clock.tick 0)) :=
  clock.covers_of_tendsto (Schedule.periodic_tendsto 0 1 zero_lt_one)

theorem start : piece 0 (clock.tick 0) ∈ W.jointRegion id gains 2 (clock.tick 0) := by
  constructor
  · apply (region _ _ _).mpr
    norm_num [piece, tick]
  · rw [AuxiliaryBounds.region_eq_box_of_one (fun _ ↦ rfl)]
    intro j
    change (piece 0 (clock.tick 0)).2 ∈ Icc (0 : ℝ) 1
    norm_num [piece, tick]

theorem step : PreservesHOCBF clock W.system (integralOutput id) gains 2 cmd piece :=
  .of_chain run (certificate _).chain (fun _ _ _ hr ↦ hr.le)

/-- HSD-007 directly supplies only the main intersection membership. -/
theorem main_region :
    ∀ t ∈ Ici (clock.tick 0),
      clock.stitch piece t ∈ W.system.hocbfRegion (integralOutput id) gains 2 t :=
  run.safe_of_hocbf_margin covered start.1 step (L := fun _ ↦ 0)
    (fun _ ↦ le_rfl) main_reserve main_loss

/-- HSD-010 directly supplies only the joint intersection membership. -/
theorem joint_region :
    ∀ t ∈ Ici (clock.tick 0), clock.stitch piece t ∈ W.jointRegion id gains 2 t :=
  run.safe_of_ihocbf_margin covered start step (certificate _).bounds
    (fun _ _ _ _ _ hr ↦ hr.le) main_margin aux_margin

end

end IntegralDemo.Margins
