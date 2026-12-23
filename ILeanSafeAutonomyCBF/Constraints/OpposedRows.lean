module

public import ILeanSafeAutonomyCBF.Constraints.JointFeasibility
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Two constraints with opposite steering coefficients (§5.2.6)

Use coordinates (steering, acceleration). The number M is the residual
at zero steering and acceleration -A. The normal coefficient n is
nonpositive in the approaching configuration. The theory concerns hard
rows at a fixed state, independent of how soft constraints are penalized.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.OpposedRows

/-- Symmetric steering and acceleration bounds. -/
def box (W A : ℝ) : Set (ℝ × ℝ) := Icc (-W) W ×ˢ Icc (-A) A

/-- The second row changes just the sign of the steering coefficient. -/
def value (M n k A : ℝ) (j : Bool) (z : ℝ × ℝ) : ℝ :=
  M + n * (z.2 + A) + (if j then k else -k) * z.1

/-- Use the same joint-input interface as for arbitrary constraint families. -/
def rows (M n k A : ℝ) (j : Bool) : Set (ℝ × ℝ) :=
  {z | 0 ≤ value M n k A j z}

variable {M n k W A B s : ℝ}

/-- Steering consumes exactly the absolute value of its contribution
to either row when both rows must be satisfied. -/
theorem min_eq (M n k A : ℝ) (z : ℝ × ℝ) :
    min (value M n k A false z) (value M n k A true z) =
      M + n * (z.2 + A) - |k * z.1| := by
  simp only [value, Bool.false_eq_true, ↓reduceIte, neg_mul]
  rcases le_total 0 (k * z.1) with h | h
  · rw [abs_of_nonneg h, min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos h, min_eq_right (by linarith)]
    ring

/-- Exact common-input test at a prescribed command. -/
theorem mem_joint_iff (M n k W A : ℝ) (z : ℝ × ℝ) :
    z ∈ jointInputs (box W A) (rows M n k A) ↔
      z ∈ box W A ∧ |k * z.1| ≤ M + n * (z.2 + A) := by
  rw [mem_jointInputs, ← sub_nonneg, ← min_eq, le_min_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h false, h true⟩, fun h j ↦ by
    cases j
    · exact h.1
    · exact h.2⟩

/-- Each separate maximum is attained by steering toward its own
favorable extreme while using the lowest admissible acceleration. -/
theorem single_max (hW : 0 ≤ W) (hA : 0 ≤ A) (hn : n ≤ 0) (hk : 0 ≤ k) (j : Bool) :
    IsGreatest (value M n k A j '' box W A) (M + k * W) := by
  refine ⟨?_, ?_⟩
  · refine ⟨(if j then W else -W, -A), ⟨?_, le_rfl, neg_le_self hA⟩, ?_⟩
    · cases j
      · exact ⟨le_rfl, neg_le_self hW⟩
      · exact ⟨neg_le_self hW, le_rfl⟩
    · cases j <;> simp [value]
  · rintro _ ⟨z, hz, rfl⟩
    have ha := mul_nonpos_of_nonpos_of_nonneg hn (neg_le_iff_add_nonneg.mp hz.2.1)
    unfold value
    apply add_le_add (add_le_of_nonpos_right ha)
    cases j
    · change -k * z.1 ≤ k * W
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le.mp hz.1.1) hk
    · exact mul_le_mul_of_nonneg_left hz.1.2 hk

/-- The maximum of the worse row is achieved at zero steering. -/
theorem joint_max (hW : 0 ≤ W) (hA : 0 ≤ A) (hn : n ≤ 0) :
    IsGreatest ((fun z ↦ min (value M n k A false z) (value M n k A true z)) ''
      box W A) M := by
  refine ⟨⟨(0, -A), ⟨⟨neg_nonpos.mpr hW, hW⟩, le_rfl, neg_le_self hA⟩, ?_⟩, ?_⟩
  · simp [min_eq]
  · rintro _ ⟨z, hz, rfl⟩
    simp only [min_eq]
    exact (sub_le_self _ (abs_nonneg _)).trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg hn (neg_le_iff_add_nonneg.mp hz.2.1)))

/-- For strict coefficients the best common command is unique.
A degenerate coefficient may leave the corresponding actuator free. -/
theorem joint_attains_iff (hn : n < 0) (hk : k ≠ 0) {z : ℝ × ℝ} (hz : z ∈ box W A) :
    min (value M n k A false z) (value M n k A true z) = M ↔ z = (0, -A) := by
  rw [min_eq]
  constructor
  · intro he
    have ha : 0 ≤ z.2 + A := by linarith [hz.2.1]
    have hna := mul_nonpos_of_nonpos_of_nonneg hn.le ha
    have hab : |k * z.1| = 0 := by linarith [abs_nonneg (k * z.1)]
    have hmul : n * (z.2 + A) = 0 := by linarith
    exact Prod.ext ((mul_eq_zero.mp (abs_eq_zero.mp hab)).resolve_left hk)
      (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left hn.ne))
  · rintro rfl
    simp

/-- Independent feasibility allows opposite witnesses. -/
theorem individual_iff (hW : 0 ≤ W) (hA : 0 ≤ A) (hn : n ≤ 0) (hk : 0 ≤ k) :
    IsIndividuallyFeasible (box W A) (rows M n k A) ↔ 0 ≤ M + k * W := by
  constructor
  · intro h
    obtain ⟨z, hz, hr⟩ := h false
    exact le_trans (show 0 ≤ value M n k A false z from hr)
      ((single_max hW hA hn hk false).2 ⟨z, hz, rfl⟩)
  · intro h j
    obtain ⟨z, hz, he⟩ := (single_max (M := M) hW hA hn hk j).1
    exact ⟨z, hz, show 0 ≤ value M n k A j z from he.symm ▸ h⟩

/-- Common feasibility is independent of the available steering range. -/
theorem joint_iff (hW : 0 ≤ W) (hA : 0 ≤ A) (hn : n ≤ 0) :
    IsJointlyFeasible (box W A) (rows M n k A) ↔ 0 ≤ M := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hu, hr⟩ := mem_jointInputs.mp hz
    exact le_trans (le_min (hr false) (hr true))
      ((joint_max (M := M) (k := k) hW hA hn).2 ⟨z, hu, rfl⟩)
  · intro h
    refine ⟨(0, -A), (mem_joint_iff _ _ _ _ _ _).mpr
      ⟨⟨⟨neg_nonpos.mpr hW, hW⟩, le_rfl, neg_le_self hA⟩, ?_⟩⟩
    simpa

/-- Exactly the states where checking the two constraints separately fails. -/
theorem conflict_iff (hW : 0 ≤ W) (hA : 0 ≤ A) (hn : n ≤ 0) (hk : 0 ≤ k) :
    (IsIndividuallyFeasible (box W A) (rows M n k A) ∧
      ¬ IsJointlyFeasible (box W A) (rows M n k A)) ↔ M ∈ Ico (-(k * W)) 0 := by
  rw [individual_iff hW hA hn hk, joint_iff hW hA hn, not_le, mem_Ico,
    neg_le_iff_add_nonneg]

/-- A common additive change to the two hard residuals changes the problem.
This threshold does not describe relaxation of the CLF. -/
theorem joint_shift_iff (hW : 0 ≤ W) (hA : 0 ≤ A) (hn : n ≤ 0) :
    IsJointlyFeasible (box W A) (rows (M + s) n k A) ↔ -M ≤ s := by
  rw [joint_iff hW hA hn, neg_le_iff_add_nonneg']

/-- Change the actuator bound, keeping both residual functions fixed.
The extra braking authority contributes exactly (-n) * (B - A). -/
theorem brake_bound_iff (hW : 0 ≤ W) (hB : 0 ≤ B) (hn : n ≤ 0) :
    IsJointlyFeasible (box W B) (rows M n k A) ↔ 0 ≤ M + (-n) * (B - A) := by
  have he : rows M n k A = rows (M + (-n) * (B - A)) n k B := by
    funext j
    ext z
    have hv : value M n k A j z = value (M + (-n) * (B - A)) n k B j z := by
      unfold value
      ring
    exact show 0 ≤ value M n k A j z ↔ 0 ≤ value (M + (-n) * (B - A)) n k B j z by rw [hv]
  rw [he, joint_iff hW hB hn]

end SafeAutonomyCBF.OpposedRows
