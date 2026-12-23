module

import Examples.RobotDiskPairQP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A pointwise repair with the original actuators

Keep the two physical disks, dynamics, slack, objective and first gain.
Only the common last linear gain of the second-order HOCBF changes.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.Learning
open Examples.RobotDisks Examples.RobotDisks.Pair

namespace RobotDiskPairGain

noncomputable section

def tuned (g : ℝ) : Online Unit State Input Bool :=
  { O with initial := start, scale := fun _ _ i ↦ if i = 0 then 1 else g }

theorem valid {g : ℝ} (hg : 0 < g) : (tuned g).Valid () := by
  intro _ i _
  exact ⟨by change (0 : ℝ) < if i = 0 then 1 else g; split <;> positivity, le_rfl⟩

def level : ℝ := R - 7 - 2 * κ / 3

theorem level_bounds : level ∈ Ioo 0.0938290 0.0938291 := by
  have h := first_bounds false 0
  rwa [Pair.first] at h

theorem level_pos : 0 < level := by linarith [level_bounds.1]

theorem initial_ok (g : ℝ) : (tuned g).InitialOK () := by
  intro j
  refine ⟨show 0 < 2 by decide, ?_⟩
  change start ∈ S.hocbfRegion (O.b j) ((tuned g).gain () j) 2 (O.τ.tick 0)
  apply mem_hocbfRegion_iff.mpr
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact (strict_levels j _ (i := 0) (by decide)).le
  · exact (strict_levels j _ (i := 1) (by decide)).le

theorem row (g t : ℝ) (j : Bool) (u : Input) :
    (tuned g).value () j (t, start) u = O.value () j (t, start) u + (g - 1) * level := by
  let p := (t, start)
  let f := S.hocbfPsi (O.b j) (O.gain () j) 1
  change totalDerivative S.timeDrift f p + powerGain g 1 (f p) + S.timeLieG f p u =
    totalDerivative S.timeDrift f p + powerGain 1 1 (f p) + S.timeLieG f p u + _
  rw [show f p = level from Pair.first j t,
    powerGain_of_nonneg level_pos.le, powerGain_of_nonneg level_pos.le, Real.rpow_one]
  ring

def threshold : ℝ := 1 - M / level

/-- Feasibility for the actual QP, with no change to the input box. -/
theorem tuned_iff (g t : ℝ) :
    ((tuned g).problem () (t, start)).IsFeasible ↔ threshold ≤ g := by
  have hs : threshold ≤ g ↔ 0 ≤ M + (g - 1) * level := by
    rw [threshold, sub_le_comm, le_div_iff₀ level_pos]
    constructor <;> intro h <;> linarith
  rw [Online.isFeasible_iff, hs]
  constructor
  · rintro ⟨u, hu, h⟩
    have hmin := le_min (h false) (h true)
    rw [row, row, min_add_add_right] at hmin
    exact hmin.trans (add_le_add_left ((joint_max t).2 ⟨u, hu, rfl⟩) _)
  · intro h
    obtain ⟨u, hu, he⟩ := (joint_max t).1
    apply Exists.intro u
    refine ⟨hu, fun j ↦ ?_⟩
    rw [row]
    rw [← he] at h
    exact h.trans (add_le_add_left (show worst t u ≤ O.value () j (t, start) u by
      cases j
      · exact min_le_left _ _
      · exact min_le_right _ _) _)

theorem threshold_bounds : threshold ∈ Ioo 1.991 1.992 := by
  unfold threshold
  constructor
  · rw [lt_sub_comm, div_lt_iff₀ level_pos]
    linarith [level_bounds.2, M_bounds.2]
  · rw [sub_lt_comm, lt_div_iff₀ level_pos]
    linarith [level_bounds.1, M_bounds.1]

/-- Equality suffices. Gain two is a simple strict example. -/
theorem repaired (t : ℝ) :
    (tuned 2).Valid () ∧ (tuned 2).InitialOK () ∧
    ((tuned threshold).problem () (t, start)).IsFeasible ∧
    ((tuned 2).problem () (t, start)).IsFeasible ∧
    ∀ j, 0 < (tuned 2).value () j (t, start) !₂[0, -0.5] := by
  refine ⟨valid (by norm_num), initial_ok _, (tuned_iff _ _).mpr le_rfl,
    (tuned_iff _ _).mpr (by linarith [threshold_bounds.2]), fun j ↦ ?_⟩
  rw [row, Pair.residual]
  norm_num
  linarith [level_bounds.1, M_bounds.1]

end
end RobotDiskPairGain
