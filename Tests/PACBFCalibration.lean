module

import Examples.PACBFForce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Calibration of the Section 6.2.3 ACC example (p. 84)

The feasibility tests do not depend on the interpretation of the small
positive number. The two weights 1/2 already exhaust the unit sum. The
scale check here concerns squared force per mass. Actual acceleration
also contains the resistance.
-/

open Set SafeAutonomyCBF.PACBF Examples.PACBFForce
open Examples.ACCResistance (table)

namespace PACBFCalibration

noncomputable section

/-- c₀, W₁, P₁, Q, with and without the separate ACC slack penalty. -/
theorem overweight {ε : ℝ} (hε : 0 < ε) :
    1 < ε + 2 * ε + 1 / 2 + 1 / 2 ∧
    1 < ε + 2 * ε + 1 / 2 + 1 / 2 + ε := by
  constructor <;> linarith

/-- The obstruction is independent of the terminal target and reference scales. -/
theorem not_valid {ε : ℝ} (hε : 0 < ε) (D : Objective 1)
    (hc : D.c₀ = ε) (hw : D.W 0 = 2 * ε) (hp : D.P 0 = 1 / 2) (hq : D.Q = 1 / 2) :
    ¬D.Valid := by
  intro hv
  have he := hv.total
  rw [Fin.sum_univ_one, Fin.sum_univ_one, hc, hw, hp, hq] at he
  exact (overweight hε).1.ne he.symm

/-- For a fixed box in (6.23), checking the forward endpoint alone
suffices precisely when the drive coefficient dominates the brake one. -/
theorem scale_iff (B : ForceBounds) (t : ℝ) :
    IsLUB ((fun u : ℝ ↦ (u / B.mass) ^ 2) '' (B.box.atTime t).inputs)
      ((B.drive t * B.gravity) ^ 2) ↔ B.brake t ≤ B.drive t := by
  have hl : B.lower t / B.mass = -(B.brake t * B.gravity) := by
    rw [ForceBounds.lower, mul_right_comm _ B.mass B.gravity,
      mul_div_cancel_right₀ _ B.mass_pos.ne', neg_mul]
  have hu : B.upper t / B.mass = B.drive t * B.gravity := by
    rw [ForceBounds.upper, mul_right_comm _ B.mass B.gravity,
      mul_div_cancel_right₀ _ B.mass_pos.ne']
  have ho := ((B.mem_iff _ _).mp (B.zero_mem t)).1.trans
    ((B.mem_iff _ _).mp (B.zero_mem t)).2
  constructor
  · intro h
    have hb : (B.lower t / B.mass) ^ 2 ≤ (B.drive t * B.gravity) ^ 2 :=
      h.1 ⟨B.lower t, (B.mem_iff _ _).mpr (left_mem_Icc.mpr ho), rfl⟩
    rw [hl, neg_sq] at hb
    exact (mul_le_mul_iff_left₀ B.gravity_pos).mp
      ((sq_le_sq₀ (mul_pos (B.brake_pos t) B.gravity_pos).le
        (mul_pos (B.drive_pos t) B.gravity_pos).le).mp hb)
  · intro h
    apply IsGreatest.isLUB
    refine ⟨⟨B.upper t, (B.mem_iff _ _).mpr (right_mem_Icc.mpr ho), ?_⟩, ?_⟩
    · exact congrArg (fun x ↦ x ^ 2) hu
    · rintro _ ⟨u, hmem, rfl⟩
      obtain ⟨hlo, hhi⟩ := (B.mem_iff _ _).mp hmem
      apply sq_le_sq'
      · exact (neg_le_neg (mul_le_mul_of_nonneg_right h B.gravity_pos.le)).trans
          (hl ▸ div_le_div_of_nonneg_right hlo B.mass_pos.le)
      · exact (div_le_div_of_nonneg_right hhi B.mass_pos.le).trans hu.le

def uLim : ℝ := (table.ca * table.gravity) ^ 2

theorem calibrated (t : ℝ) :
    uLim = 962361 / 62500 ∧
      IsLUB ((fun u : ℝ ↦ (u / table.mass) ^ 2) '' (limits.box.atTime t).inputs) uLim := by
  refine ⟨by norm_num [uLim, table], (scale_iff limits t).mpr ?_⟩
  exact (cd_bounds t).2.trans (by norm_num [limits, table])

/-- With constant symmetric 0.4 bounds a legal force can yield net
acceleration squared above that scale, already at the initial speed. -/
theorem resistance_changes_bound :
    table.lower ∈ table.system.inputs ∧
    (table.lower / table.mass) ^ 2 = uLim ∧ uLim < table.effort start.1 table.lower := by
  refine ⟨left_mem_Icc.mpr table.ordered, ?_, ?_⟩
  · norm_num [uLim, Examples.ACCResistance.Model.lower, table]
  · rw [Examples.ACCResistance.Model.effort, Examples.ACCResistance.Model.acceleration,
      ← table.moving_eq (by norm_num [start] : 0 < start.1)]
    norm_num [start, uLim, Examples.ACCResistance.Model.movingResistance,
      Examples.ACCResistance.Model.lower, table]

end

end PACBFCalibration
