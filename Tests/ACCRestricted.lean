module

import Examples.ACCRestricted
import Examples.ACCTable
import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import Mathlib.Tactic.NormNum

/-! # Example 4.4: common input on the speed boundary and a larger certificate domain -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)
open Examples.ACCResistance

namespace Tests.ACCRestricted

noncomputable section

/-- At the unit-gain speed limit, choose the distance giving Bc = 0. -/
def point : ℝ × ℝ := (10869 / 500, 5443 / 250)

theorem levels :
    0 < point.1 ∧ point.1 = table.speedLimit 1 1 ∧
    gap table.l₀ point = 2943 / 250 ∧
    table.system.autonomousPsi (gap table.l₀) (gains 1 1) 1 point = 981 / 250 ∧
    table.reduced 1 1 point = 0 ∧ table.normalized 1 1 point = 0 ∧
    table.candidate 1 1 point = 0 := by
  rw [table.first]
  norm_num [Model.reduced, Model.normalized, Model.speedLimit, Model.candidate,
    point, table, rel, gap, ratio]

theorem region :
    point ∈ table.system.hocbfRegion (output table.l₀) (gains 1 1) 2 0 := by
  rw [table.region_iff]
  norm_num [point, table, rel, gap]

theorem certificates :
    table.system.IsCBFWithOn (table.normalized 1 1) (fun s ↦ 2 * s)
      {z | z.1 ∈ Ioc 0 (table.speedLimit 1 1)} ∧
    table.system.IsCBFWithOn (table.reduced 1 1) (fun s ↦ 2 * s)
      {z | z.1 ∈ Ioc 0 (table.speedLimit 1 1)} :=
  table.speed_certificates 1 1 one_pos one_pos
    (Or.inr (classKOn_linearGain zero_lt_two _)) (Or.inr (classKOn_linearGain zero_lt_two _))

/-- Both auxiliary levels and the candidate vanish simultaneously.
The force is explicit and is the same for all four constraints. -/
theorem common (t : ℝ) :
    table.lower = -(32373 / 5) ∧ 0 < table.margin 1 1 point ∧
    (table.lower ∈ table.system.hocbfInputs (output table.l₀) (gains 1 1) 2 (t, point) ∩
      table.system.safeInputs (table.candidate 1 1) (fun s ↦ 1 * s) point ∧
    table.lower ∈ table.system.safeInputs (table.normalized 1 1) (fun s ↦ 2 * s) point ∩
      table.system.safeInputs (table.reduced 1 1) (fun s ↦ 2 * s) point) := by
  obtain ⟨hv, hs, _, _, hb, _⟩ := levels
  exact ⟨limits.1, hb.ge.trans_lt (table.reduced_lt_margin 1 1 hv),
    table.common_braking 1 1 one_pos one_pos hv hs.le hb.ge
      (Or.inr (classKOn_linearGain zero_lt_two _)) (Or.inr (classKOn_linearGain zero_lt_two _))
      (classKOn_linearGain one_pos _) t⟩

/-- Reuse the trajectory theorem on a nontrivial interval from the joint boundary. -/
theorem local_safe :
    ∃ T > (0 : ℝ), ∃ y : ℝ → ℝ × ℝ, y 0 = point ∧
      IsSolutionOn (table.system.closedLoop fun _ ↦ table.lower) y (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, 0 < (y t).1 ∧ (y t).1 ≤ table.speedLimit 1 1 ∧
        0 ≤ table.reduced 1 1 (y t) ∧ table.l₀ ≤ (y t).2 := by
  obtain ⟨hv, hs, _, _, hb, _⟩ := levels
  obtain ⟨T, hT, y, hi, hy, h⟩ := table.local_braking 1 1 one_pos one_pos hv region hb.ge hs.le
    (classKOn_linearGain one_pos _)
  exact ⟨T, hT, y, hi, hy, fun t ht ↦ ⟨(h t ht).1, (h t ht).2.2.2⟩⟩

/-- At v = 22 the cap fails but resistance still makes the best
derivative positive. No candidate safety claim is made at that speed. -/
theorem beyond_limit :
    table.speedLimit 1 1 < 22 ∧ table.candidate 1 1 (22, 0) = -(131 / 1000) ∧
      table.reserve 1 1 22 = 299 / 33000 := by
  norm_num [Model.reserve, Model.candidate, Model.speedLimit, Model.resistance,
    Real.sign_of_pos, table, rel, ratio]

theorem larger_domain :
    let V := insert 22 (Ioc 0 (table.speedLimit 1 1))
    table.system.IsCBFWithOn (table.normalized 1 1) (fun s ↦ 2 * s) {z | z.1 ∈ V} ∧
      table.system.IsCBFWithOn (table.reduced 1 1) (fun s ↦ 2 * s) {z | z.1 ∈ V} := by
  intro V
  have hv : ∀ v ∈ V, 0 < v := by
    rintro v (rfl | h)
    · norm_num
    · exact h.1
  have hr : ∀ v ∈ V, 0 ≤ table.reserve 1 1 v := by
    rintro v (rfl | h)
    · rw [beyond_limit.2.2]
      norm_num
    · exact (table.reserve_pos 1 1 one_pos one_pos (x := (v, 0)) h.1 h.2).le
  have c := table.restricted_iff 1 1 one_pos one_pos
    (Or.inr (classKOn_linearGain zero_lt_two _)) (Or.inr (classKOn_linearGain zero_lt_two _)) hv
  exact ⟨c.1.mpr hr, c.2.mpr hr⟩

end
end Tests.ACCRestricted
