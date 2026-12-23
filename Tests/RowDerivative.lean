module

import ILeanSafeAutonomyCBF.Learning.PowerChain
import ILeanSafeAutonomyCBF.Learning.RowDerivative
import all Tests.Online
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A zero-order test and a first-order control on the same integrator

At x = 0 with x' = −1 + u, the physical derivative for u = 0 is negative.
A spurious order zero can accept that input under both algebraic conventions.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem
open OnlineChecks

namespace RowDerivativeTests

noncomputable section

def Z : Online (ℝ × ℝ) ℝ ℝ Unit := { O 0 with order := fun _ ↦ 0 }

def C (m : ℕ) : StateClassifier ℝ Unit := ⟨fun _ ↦ id, fun _ ↦ m, fun _ _ ↦ id⟩

/-- The exponent test has an empty range. Even a mathematically feasible
sample QP cannot be used to infer a screened SP1 replay. -/
theorem empty_order :
    (∀ p, Z.Valid p) ∧ Z.value θ () (0, 0) 0 = 0 ∧
    (Z.problem θ (0, 0)).IsFeasible ∧ ¬ Z.InitialOK θ ∧ ¬ Z.Feasible θ := by
  have hz : Z.value θ () (0, 0) 0 = 0 := by
    change (0 : ℝ) + Z.S.timeLieG Prod.snd (0, 0) 0 = 0
    rw [map_zero, zero_add]
  have hi : ¬ Z.InitialOK θ := fun h ↦ (lt_irrefl 0) (h ()).1
  exact ⟨fun _ _ _ h ↦ (Nat.not_lt_zero _ h).elim, hz,
    Online.isFeasible_iff.mpr ⟨0, ⟨neg_one_lt_zero.le, zero_le_one⟩, fun _ ↦ hz.ge⟩, hi,
    fun ⟨_, hs⟩ ↦ hi hs.screened⟩

/-- Formula (5.21) evaluated at order zero accepts u = 0 with zero
score, but both the positive-order core and regularity block it. -/
theorem bare_input :
    (0 : ℝ) ∈ (C 0).jointInputs Z.S 0 ∧ (0 : ℝ) ∈ (C 0).accepted ∧
    (0 : ℝ) ∉ (C 0).core Z.S ∧ ¬ (C 0).Regular Z.S := by
  have hu : (0 : ℝ) ∈ Z.S.inputs := ⟨neg_one_lt_zero.le, zero_le_one⟩
  refine ⟨⟨hu, fun _ ↦ ⟨hu, ?_⟩⟩, fun _ ↦ le_rfl,
    StateClassifier.not_mem_core_of_zero (j := ()) rfl _, fun h ↦ (lt_irrefl 0) (h.order_pos ())⟩
  simp [C, autonomousValue, autonomousPsi]

theorem positive_row (u : ℝ) :
    u ∈ (C 1).inputs Z.S () 0 ↔ u = 1 := by
  change u ∈ Icc (-1 : ℝ) 1 ∧
    0 ≤ Z.S.autonomousValue id (fun _ ↦ id) 1 0 u ↔ _
  have he : Z.S.autonomousValue id (fun _ ↦ id) 1 0 u = -1 + u := by
    simp [autonomousValue, autonomousPsi, iteratedLieF, lieF, lieG, Z, O, fderiv_id]
  rw [he]
  constructor
  · intro h
    exact le_antisymm h.1.2 (by linarith [h.2])
  · rintro rfl
    norm_num

/-- The same zero input is rejected at positive order by both formulas. -/
theorem positive_order :
    (0 : ℝ) ∈ (C 1).core Z.S ∧ (0 : ℝ) ∉ (C 1).inputs Z.S () 0 ∧
    (1 : ℝ) ∈ (C 1).inputs Z.S () 0 ∧
    (O 0).value θ () (0, 0) 0 = -1 ∧ (O 0).value θ () (0, 0) 1 = 0 := by
  rw [(C 1).core_eq_of_order_one Z.S (fun _ ↦ rfl), positive_row, positive_row, row, row]
  exact ⟨fun _ ↦ le_rfl, zero_ne_one, rfl, by norm_num, by norm_num⟩

/-- On the actual hold from 1, x(1) = 0. The derivative is −1 there. -/
theorem actual_rate :
    (run 1).x 1 = 0 ∧ HasDerivWithinAt (run 1).x (-1) (Icc 0 2) 1 := by
  have hv : (O 1).Valid θ := fun _ _ _ ↦ ⟨zero_lt_one, le_rfl⟩
  have reg : (O 1).Regular θ (run 1) := by
    refine hv.regular_of_le_two (fun _ ↦ Nat.le_succ _) (fun _ _ _ ↦ contDiffAt_snd)
      (fun _ _ _ ↦ contDiffAt_const) ?_
    intro _ i hi
    change i + 1 < 1 at hi
    omega
  have hs := solves (a := 1) le_rfl (by norm_num)
  have h := hs.hasDerivWithinAt_value reg () (n := 0) Nat.one_pos (t := 1)
    (by norm_num [O, SampledData.Schedule.periodic])
  have he : (run 1).x 1 = 0 := sub_self _
  change HasDerivWithinAt (run 1).x
    ((O 1).value θ () (1, (run 1).x 1) 0 - powerGain 1 1 ((run 1).x 1)) _ 1 at h
  rw [he, row, powerGain_of_nonneg le_rfl, Real.rpow_one] at h
  exact ⟨he, by simpa [O, SampledData.Schedule.periodic] using h⟩

end
end RowDerivativeTests
