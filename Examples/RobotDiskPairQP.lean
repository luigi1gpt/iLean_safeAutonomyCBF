module

public import Examples.RobotDiskPair
public import ILeanSafeAutonomyCBF.Constraints.OpposedRows
public import ILeanSafeAutonomyCBF.Constraints.InputGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Separate and common QP witnesses on the two-disk bisector

All comparisons of rows use the actual Euclidean controls at the same
state and time. Only the final section varies the actuator limits.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning

namespace Examples.RobotDisks.Pair

@[expose] public noncomputable section

def N : ℝ := -2 / Real.sqrt 13

theorem N_neg : N < 0 := by unfold N; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem box_iff (u : Input) :
    u ∈ S.inputs ↔ (u 0, u 1) ∈ OpposedRows.box 0.2 0.5 :=
  inputs u

theorem value_eq (j : Bool) (t : ℝ) (u : Input) :
    O.value () j (t, start) u = OpposedRows.value M N κ 0.5 j (u 0, u 1) := by
  rw [residual, OpposedRows.value, N, show (1 / 2 : ℝ) = 0.5 by norm_num]

/-- Different steering signs are needed to attain the two separate maxima. -/
def separate (j : Bool) : Input := !₂[if j then 0.2 else -0.2, -0.5]

theorem separate_spec (j : Bool) (t : ℝ) :
    separate j ∈ S.inputs ∧ O.value () j (t, start) (separate j) = M + κ * 0.2 := by
  constructor
  · rw [inputs]
    cases j <;> norm_num [separate]
  · rw [value_eq]
    cases j <;> norm_num [OpposedRows.value, separate]

theorem single_max (j : Bool) (t : ℝ) :
    IsGreatest ((O.value () j (t, start)) '' S.inputs) (M + κ * 0.2) := by
  refine ⟨⟨separate j, (separate_spec j t).1, (separate_spec j t).2⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [value_eq]
  exact (OpposedRows.single_max (M := M) (W := 0.2) (A := 0.5)
    (by norm_num) (by norm_num) N_neg.le κ_pos.le j).2 ⟨_, (box_iff _).mp hu, rfl⟩

theorem isolated_optimum (j : Bool) (t : ℝ) :
    ((O.isolated j).problem () (t, start)).HasOptimum := by
  have hc : IsCompact S.inputs := InputBox.isCompact_euclidean _ _
  rw [Online.hasOptimum_iff hc (continuous_id.pow 2), ← Online.isFeasible_iff,
    Online.isolated_feasible_iff]
  exact ⟨separate j, (separate_spec j t).1, (separate_spec j t).2.symm ▸ single_pos.le⟩

/-- The smaller of the actual hard residuals, before CLF relaxation. -/
def worst (t : ℝ) (u : Input) : ℝ :=
  min (O.value () false (t, start) u) (O.value () true (t, start) u)

theorem worst_eq (t : ℝ) (u : Input) :
    worst t u = M + N * (u 1 + 0.5) - |κ * u 0| := by
  rw [worst, value_eq, value_eq, OpposedRows.min_eq]

theorem joint_max (t : ℝ) : IsGreatest (worst t '' S.inputs) M := by
  constructor
  · refine ⟨!₂[0, -0.5], (inputs _).mpr (by norm_num), ?_⟩
    norm_num [worst_eq]
  · rintro _ ⟨u, hu, rfl⟩
    rw [worst, value_eq, value_eq]
    exact (OpposedRows.joint_max (M := M) (k := κ) (W := 0.2) (A := 0.5)
      (by norm_num) (by norm_num) N_neg.le).2 ⟨_, (box_iff _).mp hu, rfl⟩

theorem joint_max_iff (t : ℝ) {u : Input} (hu : u ∈ S.inputs) :
    worst t u = M ↔ u 0 = 0 ∧ u 1 = -0.5 := by
  rw [worst, value_eq, value_eq,
    OpposedRows.joint_attains_iff N_neg κ_pos.ne' ((box_iff _).mp hu)]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

theorem no_common (t : ℝ) :
    ¬ ∃ u ∈ S.inputs, ∀ j, 0 ≤ O.value () j (t, start) u := by
  rintro ⟨u, hu, h⟩
  exact M_neg.not_ge (le_trans (show 0 ≤ worst t u from le_min (h false) (h true))
    ((joint_max t).2 ⟨u, hu, rfl⟩))

/-- In particular the slack, unrestricted in the actual point problem,
cannot turn this failure of hard constraints into a feasible decision. -/
theorem infeasible (t : ℝ) : ¬ (O.problem () (t, start)).IsFeasible :=
  Online.isFeasible_iff.not.mpr (no_common t)

theorem individual_not_joint (t : ℝ) :
    IsIndividuallyFeasible S.inputs (fun j ↦ {u | 0 ≤ O.value () j (t, start) u}) ∧
      ¬ IsJointlyFeasible S.inputs (fun j ↦ {u | 0 ≤ O.value () j (t, start) u}) := by
  refine ⟨fun j ↦ ?_, isJointlyFeasible_iff.not.mpr (no_common t)⟩
  exact ⟨separate j, (separate_spec j t).1, show 0 ≤ O.value () j (t, start) (separate j)
    from (separate_spec j t).2.symm ▸ single_pos.le⟩

/-- A hypothetical robot differing only in its actuator limits.
No extra slack is added to the two safety constraints. -/
def resized (W B : ℝ) : Online Unit State Input Bool :=
  { O with initial := start, S := { S with
      inputs := (InputBox.euclidean ![-W, -B] ![W, B]).inputs
      closed_inputs := (InputBox.euclidean ![-W, -B] ![W, B]).isClosed_inputs } }

theorem resized_box (W B : ℝ) (u : Input) :
    u ∈ (resized W B).S.inputs ↔ (u 0, u 1) ∈ OpposedRows.box W B := by
  refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ ?_⟩
  fin_cases i
  · exact h.1
  · exact h.2

/-- Sharp braking threshold at this point; independent of steering range. -/
def requiredBrake : ℝ := 1 / 2 - M * Real.sqrt 13 / 2

theorem brake_threshold : requiredBrake ∈ Ioo 0.66766 0.66767 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  have hl : 3.60555 < Real.sqrt 13 := by nlinarith [Real.sqrt_nonneg 13]
  have hu : Real.sqrt 13 < 3.60556 := by nlinarith
  have low := mul_le_mul_of_nonneg_left hl.le (neg_nonneg.mpr M_neg.le)
  have high := mul_le_mul_of_nonneg_left hu.le (neg_nonneg.mpr M_neg.le)
  unfold requiredBrake
  constructor <;> linarith [M_bounds.1, M_bounds.2]

theorem resized_iff {W B : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B) (t : ℝ) :
    ((resized W B).problem () (t, start)).IsFeasible ↔ requiredBrake ≤ B := by
  have he (j : Bool) (u : Input) : (resized W B).value () j (t, start) u =
      OpposedRows.value M N κ 0.5 j (u 0, u 1) := value_eq j t u
  have hi : ((resized W B).problem () (t, start)).IsFeasible ↔
      IsJointlyFeasible (OpposedRows.box W B) (OpposedRows.rows M N κ 0.5) := by
    rw [Online.isFeasible_iff, isJointlyFeasible_iff]
    constructor
    · rintro ⟨u, hu, hh⟩
      exact ⟨(u 0, u 1), (resized_box _ _ _).mp hu,
        fun j ↦ show 0 ≤ OpposedRows.value M N κ 0.5 j (u 0, u 1) by rw [← he]; exact hh j⟩
    · rintro ⟨p, hp, hh⟩
      refine ⟨!₂[p.1, p.2], (resized_box _ _ _).mpr hp, fun j ↦ ?_⟩
      rw [he]
      exact hh j
  rw [hi, OpposedRows.brake_bound_iff hW hB N_neg.le, N, requiredBrake]
  have hs : 0 < Real.sqrt 13 := by positivity
  rw [← mul_le_mul_iff_right₀ hs]
  field_simp
  constructor <;> intro h <;> linarith

end
end Examples.RobotDisks.Pair
