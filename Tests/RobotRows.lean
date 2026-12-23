module

import all Examples.RobotDiskOCP
import ILeanSafeAutonomyCBF.Feasibility.RowBridge
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum

/-! # Four smooth physical rows and six-second restarts for the two-disk robot

Squaring the radial inequality preserves the safe set even at the disk
centres. Only the physical feasible domain is compared here. In particular,
the two versions of the disk margin can have different HOCBF rows.
-/

open Set SafeAutonomyCBF Examples.RobotDisks

namespace RobotRowsTests

noncomputable section

/-- Left indices select the disks, right indices the two speed bounds. -/
def rows : Bool ⊕ Bool → State → ℝ
  | .inl j => fun z ↦ (z.1 - (center j).1) ^ 2 + (z.2.1 - (center j).2) ^ 2 - 7 ^ 2
  | .inr false => fun z ↦ z.2.2.2
  | .inr true => fun z ↦ 2 - z.2.2.2

theorem smooth (j : Bool ⊕ Bool) : ContDiff ℝ 1 (rows j) := by
  rcases j with j | (_ | _) <;> simp only [rows] <;> fun_prop

theorem disk_iff (j : Bool) (z : State) : 0 ≤ rows (.inl j) z ↔ 0 ≤ b j z := by
  simp only [rows, b, Examples.Unicycle.margin, Examples.Unicycle.radius,
    Examples.Unicycle.X, Examples.Unicycle.Y, geo, sub_nonneg, ← sq]
  exact (Real.le_sqrt' (by norm_num : (0 : ℝ) < 7)).symm

theorem safe_iff (z : State) : (∀ j, 0 ≤ rows j z) ↔ Safe z := by
  constructor
  · intro h
    exact ⟨fun j ↦ (disk_iff j z).mp (h (.inl j)), h (.inr false), sub_nonneg.mp (h (.inr true))⟩
  · rintro ⟨hd, hv⟩ (j | (_ | _))
    · exact (disk_iff j z).mpr (hd j)
    · exact hv.1
    · exact sub_nonneg.mpr hv.2

/-- The same physical trajectory and the same control serve all four rows. -/
theorem plan_iff (z : State) (x : ℝ → State) (u : ℝ → Input) :
    S.RowsPlan rows 6 z x u ↔ x 0 = z ∧
      IsSolutionOn (S.closedLoop fun p ↦ u p.1) x (Icc 0 6) ∧
      ∀ t ∈ Icc (0 : ℝ) 6, u t ∈ S.inputs ∧ Safe (x t) := by
  simp only [ControlAffineSystem.RowsPlan, safe_iff]

theorem feasible_iff (z : State) : S.RowsFeasible rows 6 z ↔ FeasibleStart z := by
  simp only [ControlAffineSystem.RowsFeasible, plan_iff, FeasibleStart]

theorem both_starts : S.RowsFeasible rows 6 good ∧ S.RowsFeasible rows 6 bad :=
  ⟨(feasible_iff good).mpr good_feasible, (feasible_iff bad).mpr bad_feasible⟩

/-- The physical run from the second start exists for all nonnegative times. -/
theorem actual_run :
    braking 0 = bad ∧ IsSolution (S.closedLoop fun p ↦ brakeInput p.1) braking := by
  refine ⟨by norm_num [braking, brakeX, brakeSpeed, remaining, bad, max_def], ?_⟩
  intro t _
  rw [ControlAffineSystem.closedLoop, dynamics]
  have hd := (brakeX_deriv t).prodMk ((hasDerivAt_const t (28 : ℝ)).prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk (brakeSpeed_deriv t)))
  have hω : brakeInput t 0 = 0 := rfl
  have hu : brakeInput t 1 = brakeAccel t := rfl
  unfold braking
  simpa only [axis, flow, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, hω, hu]
    using hd.hasDerivWithinAt (s := Ici 0)

/-- At every observation time the explicit braking law extends for another
six seconds. Its constant tail supplies time beyond the original horizon. -/
theorem restart (a : ℝ) (ha : 0 ≤ a) :
    S.RowsPlan rows 6 (braking a) (fun t ↦ braking (a + t)) (fun t ↦ brakeInput (a + t)) := by
  refine (plan_iff _ _ _).mpr ⟨by rw [add_zero], ?_, ?_⟩
  · have hm : MapsTo (fun t ↦ a + t) (Icc (0 : ℝ) 6) (Ici 0) :=
      fun _ ht ↦ add_nonneg ha ht.1
    intro t ht
    have hs : HasDerivWithinAt (fun r ↦ a + r) 1 (Icc (0 : ℝ) 6) t :=
      ((hasDerivAt_id' t).const_add a).hasDerivWithinAt
    simpa only [Function.comp_def, ControlAffineSystem.closedLoop, one_smul] using
      (actual_run.2 _ (hm ht)).scomp t hs hm
  · intro t ht
    obtain ⟨hu, hv⟩ := brake_bounds (add_nonneg ha ht.1)
    refine ⟨(inputs _).mpr ⟨?_, hu⟩, fun j ↦ le_trans (by norm_num) (braking_clearance j _), hv⟩
    change (-0.2 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0.2
    norm_num

/-- A concrete OCP container. These objective data do not constrain feasibility. -/
def problem : OCP State Input (Fin 2) where
  sys := S
  box := box
  inputs_eq := rfl
  T := 6
  T_pos := by norm_num
  initial := good
  target := axis 45 0
  running := id
  increasing := strictMono_id.strictMonoOn _
  weight := 1
  weight_nonneg := zero_le_one
  b := rows (.inl false)
  smooth := smooth _

/-- The classical OCP recovers the full physical feasible domain. -/
theorem classical_iff (z : State) :
    z ∈ (problem.withRows rows smooth).feasibleStarts ↔ FeasibleStart z :=
  (problem.mem_withRows_iff rows smooth z).trans (feasible_iff z)

example : good ∈ (problem.withRows rows smooth).feasibleStarts ∧
    bad ∈ (problem.withRows rows smooth).feasibleStarts :=
  ⟨(classical_iff good).mpr good_feasible, (classical_iff bad).mpr bad_feasible⟩

/-- The same time-translated input and state witness the restarted classical OCP. -/
theorem classical_restart (a : ℝ) (ha : 0 ≤ a) :
    ({ problem.withRows rows smooth with initial := braking a } : OCP State Input (Fin 2)).Feasible
      (fun t ↦ braking (a + t)) (fun t ↦ brakeInput (a + t)) :=
  (problem.withRows_feasible_iff rows smooth (braking a) _ _).mpr (restart a ha)

end
end RobotRowsTests
