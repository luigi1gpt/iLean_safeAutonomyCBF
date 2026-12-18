module

import ILeanSafeAutonomyCBF.Constraints.BoxSupport
import Mathlib.Tactic.NormNum

/-! # §4.1. Signed margins, endpoint choices and degenerate input boxes -/

open SafeAutonomyCBF

namespace BoxMarginTests

noncomputable section

-- The row -u ≤ -2 just touches [0, 2]. No strictly positive slack is attainable.
def lowerRow : AffineConstraint ℝ := ⟨-ContinuousLinearMap.id ℝ ℝ, -2⟩

example :
    ((InputBox.scalar 0 2).inputs ∩ lowerRow.inputs).Nonempty ∧
      lowerRow.margin (InputBox.scalar 0 2).inputs = 0 := by
  have h₂ : (2 : ℝ) ∈ (InputBox.scalar 0 2).inputs := InputBox.mem_scalar.mpr (by norm_num)
  have hc := InputBox.isCompact_scalar 0 2
  have hne : (InputBox.scalar 0 2).inputs.Nonempty := ⟨2, h₂⟩
  have hm : 0 ≤ lowerRow.margin (InputBox.scalar 0 2).inputs :=
    (lowerRow.le_margin_iff hc hne).mpr ⟨2, h₂, by simp [AffineConstraint.slack, lowerRow]⟩
  refine ⟨(lowerRow.feasible_iff_margin_nonneg hc hne).mpr hm, le_antisymm ?_ hm⟩
  obtain ⟨u, hu, h⟩ := (lowerRow.le_margin_iff hc hne).mp le_rfl
  exact h.trans (sub_nonpos.mpr (neg_le_neg (InputBox.mem_scalar.mp hu).2))

-- On the singleton {0}, the same row fails.
example : ¬ ((InputBox.scalar 0 0).inputs ∩ lowerRow.inputs).Nonempty := by
  have hc := InputBox.isCompact_scalar 0 0
  have hne : (InputBox.scalar 0 0).inputs.Nonempty :=
    ⟨0, InputBox.mem_scalar.mpr ⟨le_rfl, le_rfl⟩⟩
  rw [lowerRow.feasible_iff_margin_nonneg hc hne, lowerRow.le_margin_iff hc hne]
  rintro ⟨u, hu, h⟩
  obtain ⟨hl, hh⟩ := InputBox.mem_scalar.mp hu
  norm_num [AffineConstraint.slack, lowerRow, le_antisymm hh hl] at h

-- Coefficients (1, -1, 0) select (1, 2, 1) in [1, 2]³.
def mixedRow : AffineConstraint (EuclideanSpace ℝ (Fin 3)) :=
  ⟨EuclideanSpace.proj 0 - EuclideanSpace.proj 1, 0⟩

example :
    mixedRow.margin (InputBox.euclidean (fun _ ↦ 1) (fun _ ↦ 2)).inputs = 1 ∧
    mixedRow.minCorner (fun _ ↦ 1) (fun _ ↦ 2) 2 = 1 := by
  rw [mixedRow.margin_euclidean (fun _ ↦ by norm_num)]
  norm_num [AffineConstraint.slack, AffineConstraint.minCorner, mixedRow, PiLp.single_apply]

-- The consistency check is essential even for the tautological row 0 ≤ 0.
example : ¬ ((InputBox.euclidean (fun _ : Unit ↦ 1) (fun _ ↦ 0)).inputs ∩
    (AffineConstraint.mk 0 0).inputs).Nonempty := by
  rw [AffineConstraint.feasible_euclidean_iff]
  exact fun h ↦ zero_lt_one.not_ge (h.1 ())

end

end BoxMarginTests
