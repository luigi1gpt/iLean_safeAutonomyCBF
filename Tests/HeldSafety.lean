module

import ILeanSafeAutonomyCBF.Synthesis.HeldSafety
import ILeanSafeAutonomyCBF.Synthesis.HOCBFQP
import Examples.IntegralBarrier
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A change of held input with an active auxiliary row at the switch

On [0,1] the augmented decision is (-1/2,1/2), so the integrated plant
input grows from 0 to 1/2. The upper row consumes its entire reserve.
From time 1 both commands are zero. The two derivatives at 1 disagree.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.SampledData
open Examples.IntegralBarrier

namespace HeldSafetyChecks

noncomputable section

def clock := Schedule.periodic 0 1 zero_lt_one

def rate : ℕ → ℝ
  | 0 => 1 / 2
  | _ + 1 => 0

def ramp : ℕ → ℝ → ℝ
  | 0 => fun t ↦ t * (1 / 2)
  | _ + 1 => fun _ ↦ 1 / 2

def cmd (n : ℕ) : Plane := (-rate n, rate n)
def state (n : ℕ) (t : ℝ) : State := ((1, -ramp n t), ramp n t)

theorem run : IsHeldExecution clock W.system cmd state := by
  refine ⟨fun _ ↦ ⟨mem_univ _, mem_univ _⟩, ?_, ?_⟩
  · intro n t _
    have h : HasDerivAt (ramp n) (rate n) t := by
      cases n with
      | zero => simpa [ramp, rate] using (hasDerivAt_id' t).mul_const (1 / 2)
      | succ n => exact hasDerivAt_const t (1 / 2)
    have hd := ((hasDerivAt_const t (1 : ℝ)).prodMk h.neg).prodMk h
    convert hd.hasDerivWithinAt using 1
    · rfl
    · ext <;> simp [state, W, IntegralExtension.system, augment, closedLoop, cmd, plant,
        Examples.IntegralBounds.integrator, Examples.SingleIntegrator.integrator]
  · intro n
    cases n <;> norm_num [state, ramp, clock, Schedule.periodic]

theorem start : state 0 (clock.tick 0) ∈ W.jointRegion Prod.fst gains 2 (clock.tick 0) := by
  constructor
  · intro i hi
    change 0 ≤ W.system.hocbfPsi out gains i _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact zero_le_one
    · rw [first]
      simp [state]
  · rw [AuxiliaryBounds.region_eq_box_of_one (fun _ ↦ rfl)]
    change ramp 0 (clock.tick 0) ∈ (Examples.IntegralBounds.bounds 0 1).box
    rw [Examples.IntegralBounds.box]
    norm_num [ramp, clock, Schedule.periodic]

theorem main_value (n : ℕ) (t : ℝ) :
    W.system.hocbfValue out gains 2 (t, state n t) (cmd n) = 1 := by
  rw [value]
  simp [state, cmd]

theorem feasible (n : ℕ) (t : ℝ) (ht : t ∈ Icc (clock.tick n) (clock.tick (n + 1))) :
    (W.ihocbfQP Prod.fst gains 2 (t, state n t) Empty.elim ⟨0, 0⟩
      (fun z ↦ z.1 ^ 2 + z.2 ^ 2) 1 zero_le_one).Feasible (cmd n, 0) := by
  rw [IntegralExtension.ihocbfQP_feasible_iff]
  refine ⟨⟨⟨mem_univ _, ?_⟩, (main_value n t).symm ▸ zero_le_one⟩, fun i ↦ i.elim, ?_⟩
  · change rate n ∈ (Examples.IntegralBounds.bounds 0 1).inputs
      Examples.IntegralBounds.integrator (t, ramp n t)
    rw [Examples.IntegralBounds.inputs]
    cases n <;> norm_num [rate, ramp, clock, Schedule.periodic] at ht ⊢
    constructor <;> linarith
  · simp

theorem covered : clock.Covers (Ici (clock.tick 0)) :=
  clock.covers_of_tendsto (Schedule.periodic_tendsto 0 1 zero_lt_one)

theorem step : PreservesHOCBF clock W.system out gains 2 cmd state :=
  .of_chain run (chain _) (fun _ _ _ hr ↦ hr.le)

example : ∀ t ∈ Ici (clock.tick 0), clock.stitch state t ∈ W.jointRegion Prod.fst gains 2 t :=
  run.safe_of_ihocbf covered start step (certificate _).bounds
    (Examples.IntegralBounds.bounds_sign 0 1) fun n t ht ↦
      (IntegralExtension.ihocbfQP_feasible_iff.mp (feasible n t ht)).1

theorem auxiliary_value (n : ℕ) (side : Bool) (t : ℝ) :
    W.aux.hocbfValue (W.bounds.margin () side) (W.bounds.gain () side)
      (W.bounds.order ()) (t, (state n t).2) (cmd n).2 =
      if side then 1 - ramp n t - rate n else ramp n t + rate n := by
  let z := ramp n t
  change W.aux.hocbfValue (W.bounds.margin () side) (fun _ ↦ id) 1 (t, z) (rate n) = _
  rw [hocbfValue, hocbfPsi_succ, hocbfPsi_zero, timeLieG, lieG]
  unfold totalDerivative
  have hd := hasFDerivAt_snd (𝕜 := ℝ) (p := (t,z))
  have he := hasFDerivAt_id (𝕜 := ℝ) z
  cases side
  · change fderiv ℝ (fun p : ℝ × ℝ ↦ p.2 - 0) (t,z) (1,0) + (z - 0) +
        fderiv ℝ (fun w : ℝ ↦ w - 0) z (rate n) = z + rate n
    erw [(hd.sub_const 0).fderiv, (he.sub_const 0).fderiv]
    simp
  · change fderiv ℝ (fun p : ℝ × ℝ ↦ 1 - p.2) (t,z) (1,0) + (1 - z) +
        fderiv ℝ (fun w : ℝ ↦ 1 - w) z (rate n) = 1 - z - rate n
    erw [(hd.const_sub 1).fderiv, (he.const_sub 1).fderiv]
    simp [sub_eq_add_neg]

theorem joint :
    ∀ t ∈ Ici (clock.tick 0), clock.stitch state t ∈ W.jointRegion Prod.fst gains 2 t := by
  refine run.safe_of_ihocbf_margin covered start step (certificate _).bounds
    (Examples.IntegralBounds.bounds_sign 0 1) ?_ ?_
  · intro n
    change HasHoldMargin _ _ (fun s ↦ W.system.hocbfValue out gains 2 (s, state n s) (cmd n))
    simp_rw [main_value]
    exact .of_lipschitz (LipschitzWith.const _).lipschitzOnWith (by simp)
  · rintro n ⟨⟩ side
    simp_rw [auxiliary_value]
    refine ⟨rate n, ?_, ?_, ?_⟩
    · cases n <;> norm_num [rate]
    · cases n <;> cases side <;> norm_num [clock, Schedule.periodic, ramp, rate]
    · intro t ht
      cases n <;> cases side <;> norm_num [clock, Schedule.periodic, ramp, rate] at ht ⊢ <;>
        linarith

example : ∀ t ∈ Ici (clock.tick 0), (clock.stitch state t).1 ∈ safeSet Prod.fst ∧
    W.R (clock.hold cmd t).1 + W.J (clock.stitch state t).2 ∈ plant.inputs :=
  run.project_safe (by decide) (fun _ ↦ Nat.one_pos) joint

end

end HeldSafetyChecks
