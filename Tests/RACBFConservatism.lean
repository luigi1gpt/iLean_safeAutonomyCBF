module

import Examples.RACBFProjection
import Examples.PACBFTube
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict nominal force projections at one common physical ACC state

Use the road coefficient 0.23 for all three controllers. Both disturbances
are zero in this comparison. The witnesses are stated as net accelerations,
then converted to forces with the drag at the common speed.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open SafeAutonomyCBF.ControlAffineSystem
open Examples
open Examples.ACC (gap rel output)
open Examples.ACCResistance (table Model gains)
open Examples.PACBFACC (noisyRoad)

namespace Tests.RACBFConservatism

noncomputable section

def state : ℝ × ℝ := (table.vp, 14)

def box := (noisyRoad.box.atTime 0).inputs

def relaxation : Set ℝ :=
  {u | ∃ z, (RACBFACC.comparison noisyRoad 0 0 0 state 3 0).Feasible z ∧ z.1.1 = u}

def fixed : Set ℝ :=
  box ∩ table.system.hocbfInputs (output table.l₀) (gains (1 / 10) 1) 2 (0, state)

def penalty : Set ℝ :=
  {u | ∃ z, (PACBFACC.point noisyRoad 0 0 0 (Real.exp (-12)) state (1 / 10)).Feasible z ∧
    z.1.1 = u}

/-- Both RACBF chains and the unshifted gap chain start strictly inside. -/
theorem strict_levels :
    0 < gap table.l₀ state - 3 ∧
    0 < RACBF.Gap.level (1/10) 0 (gap table.l₀ state) (rel table.vp state) 3 0 ∧
    0 < (3 : ℝ) - 1 ∧ 0 < (0 : ℝ) + 1 / 10 * (3 - 1) ∧
    0 < gap table.l₀ state ∧
    0 < RobustGap.level 0 (gap table.l₀ state) (rel table.vp state) (1/10) := by
  norm_num [RACBF.Gap.level, RobustGap.level, gap, rel, state, table]

theorem relaxation_iff (u : ℝ) :
    u ∈ relaxation ↔ u ∈ box ∧ table.acceleration state.1 u ≤ 3 / 10 := by
  rw [relaxation, mem_ofPred, RACBFACC.comparison, RACBFACC.tuned,
    RACBFACC.projected_iff, RACBF.Gap.matched]
  norm_num [box, gap, rel, state, table]

private theorem static {u : ℝ} (hu : u ∈ box) : u ∈ table.system.inputs := by
  have h := (noisyRoad.mem_iff 0 u).mp hu
  change u ∈ Icc table.lower table.upper
  norm_num [noisyRoad, PACBFForce.limits, ForceBounds.lower, ForceBounds.upper,
    Model.lower, Model.upper, table, mem_Icc] at h ⊢
  exact ⟨by linarith [h.1], h.2⟩

theorem fixed_iff (u : ℝ) :
    u ∈ fixed ↔ u ∈ box ∧ table.acceleration state.1 u ≤ 2 / 5 := by
  have hv : 0 < state.1 := by norm_num [state, table]
  rw [fixed, mem_inter_iff, mem_hocbfInputs_iff, table.acceleration_iff _ _ _ hv]
  refine and_congr_right fun hu ↦ ?_
  rw [and_iff_right (static hu), Model.acceleration, sub_div]
  norm_num [Model.cap, rel, gap, state, table]
  constructor <;> intro h <;> linarith

/-- For any allowed force choose zero auxiliary rate and a sufficiently
large last penalty. Both tracking slacks are supplied by their own rows. -/
theorem penalty_iff (u : ℝ) : u ∈ penalty ↔ u ∈ box := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (noisyRoad.mem_iff 0 _).mpr hz.1.1
  · intro hu
    let m := max 0 (5 / 2 * table.acceleration state.1 u)
    have hm : 5 / 2 * table.acceleration state.1 u ≤ m := le_max_right _ _
    refine ⟨((u, 0), m, PACBFACC.soft state (1/10) (u, 0)), ?_, rfl⟩
    rw [PACBFACC.point, RobustGap.feasible_iff]
    refine ⟨(noisyRoad.mem_iff 0 _).mp hu, ?_, le_max_left _ _, ?_, fun _ ↦ le_rfl⟩
    · norm_num
    · norm_num [RobustGap.row, RobustGap.level, rel, gap, state, table] at hm ⊢
      linarith

def force (a : ℝ) := table.resistance state.1 + a * table.mass

theorem net (a : ℝ) : table.acceleration state.1 (force a) = a := by
  rw [force, Model.acceleration, add_sub_cancel_left, mul_div_cancel_right₀ _ table.mass_pos.ne']

theorem witnesses :
    force (7/20) ∈ fixed ∧ force (7/20) ∉ relaxation ∧
    force (1/2) ∈ penalty ∧ force (1/2) ∉ fixed := by
  have hb : force (7/20) ∈ box ∧ force (1/2) ∈ box := by
    rw [box, noisyRoad.mem_iff, noisyRoad.mem_iff]
    norm_num [force, state, noisyRoad, PACBFForce.limits, ForceBounds.lower,
      ForceBounds.upper, Model.resistance, table, Real.sign_of_pos]
  rw [fixed_iff, relaxation_iff, penalty_iff, fixed_iff, net, net]
  norm_num [hb.1, hb.2]

/-- Strict containment of the instantaneous physical force sets at this
state only. No implication for the order of activation times is used. -/
theorem strict_chain : relaxation ⊂ fixed ∧ fixed ⊂ penalty ∧ penalty = box := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := witnesses
  refine ⟨⟨?_, fun h ↦ h₂ (h h₁)⟩, ⟨?_, fun h ↦ h₄ (h h₃)⟩, Set.ext penalty_iff⟩
  · intro u hu
    obtain ⟨hb, ha⟩ := (relaxation_iff u).mp hu
    exact (fixed_iff u).mpr ⟨hb, ha.trans (by norm_num)⟩
  · exact fun u hu ↦ (penalty_iff u).mpr ((fixed_iff u).mp hu).1

end

end Tests.RACBFConservatism
