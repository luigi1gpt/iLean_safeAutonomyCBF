module

import all Tests.JointExtrema
import ILeanSafeAutonomyCBF.EventDriven.Extrema
import ILeanSafeAutonomyCBF.EventDriven.RobustRow
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Checking attainment and the limits of the search domain -/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven JointExtremaTests

namespace RobustExtremaTests

theorem compact : IsCompact C.points :=
  Cell.points_compact (ContinuousLinearEquiv.funUnique Unit ℝ ℝ).symm
    (fun _ _ ↦ rfl) isClosed_univ continuous_id

theorem attained : ∃ S : Envelope Unit, Exact C A id (fun _ ↦ 1) S ∧
    ∃ j, IsLeast (C.base A id '' C.points) j := by
  have hn := C.points_nonempty (mem_univ _) le_rfl (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num [C])
  exact Exact.exists_with_joint A _ hn compact contDiff_id continuousOn_id

theorem no_common_witness : ¬ ∃ q ∈ C.points,
    C.drift A q = R.f ∧ C.comparison id q = R.k ∧ C.noise q = R.d := by
  rw [← separate.sum_eq_joint_iff joint]
  norm_num [R]

theorem combined_only :
    ¬ 0 ≤ R.row (fun _ ↦ 2) ∧
    ∀ p ∈ C.points, 0 ≤ modelCBFValue A C.b id p.1 p.2.1 p.2.2 (command (fun _ : Unit ↦ 1)
      (fun _ ↦ 2)) := by
  refine ⟨mt (thresholds 2).1.mp (by norm_num), fun p hp ↦ ?_⟩
  exact ((thresholds 2).2.mpr le_rfl).trans ((separate.joint joint).row_le hp _)

/-- An open model domain can lose a finite infimum even with a safe reset. -/
noncomputable def openCell : Cell ℝ Unit := { C with X := Iio 2 }

theorem unattained (S : Envelope Unit) : ¬ Exact openCell A id (fun _ ↦ 1) S := by
  intro h
  obtain ⟨p, hp, hf⟩ := h.drift.1
  have hy : p.1 < 2 := hp.1.1
  have hl : -2 ≤ p.1 := by simpa [openCell, C] using (hp.1.2 ()).1
  let y := (p.1 + 2) / 2
  have hm : y < 2 := by unfold y; linarith
  have h0 : 0 ≤ y := by unfold y; linarith
  have hq : (y, 0, 0) ∈ openCell.points := by
    refine ⟨⟨hm, fun _ ↦ ?_⟩, fun _ ↦ ?_, ?_, fun _ ↦ ?_⟩
    · change 0 - 2 ≤ y ∧ y ≤ 0 + 2
      constructor <;> linarith
    · norm_num [openCell, C]
    · simpa [openCell, C] using h0
    · norm_num [openCell, C]
  have bad : S.f ≤ C.drift A (y, 0, 0) := h.drift.2 ⟨_, hq, rfl⟩
  change C.drift A p = S.f at hf
  rw [drift] at hf bad
  change S.f ≤ -y at bad
  unfold y at bad
  linarith

end RobustExtremaTests
