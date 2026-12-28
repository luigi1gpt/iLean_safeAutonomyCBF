module

import ILeanSafeAutonomyCBF.CBF.Basic
import ILeanSafeAutonomyCBF.Dynamics.BoundaryTransfer
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two limits of boundary feasibility transfer in Section 7.1

At the boundary of the half-line the output is the identity. Reflecting
the input preserves the restricted velocity set but reverses the commands.
Removing a single endpoint can preserve the supremum and lose feasibility.
-/

open Set SafeAutonomyCBF.ModelMatching

namespace BoundaryTransferTests

noncomputable section

def box : Set ℝ := Icc (-(1 / 2)) (1 / 2)

def model (_ u : ℝ) := u - 1 / 4

def reflected (_ u : ℝ) := -u - 1 / 4

theorem reflected_image : velocitySet model 0 box = velocitySet reflected 0 box := by
  have neg {u : ℝ} (hu : u ∈ box) : -u ∈ box := by
    exact ⟨neg_le_neg hu.2, by linarith [hu.1]⟩
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨-u, neg hu, by simp [reflected, model]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨-u, neg hu, rfl⟩

/-- A feasible command can always be found on each side, but no command
satisfies the two boundary inequalities simultaneously. -/
theorem separate_commands :
    (boundaryInputs model id 0 box).Nonempty ∧
    (boundaryInputs reflected id 0 box).Nonempty ∧
    Disjoint (boundaryInputs model id 0 box) (boundaryInputs reflected id 0 box) := by
  have hm : (boundaryInputs model id 0 box).Nonempty :=
    ⟨1 / 4, by norm_num [boundaryInputs, box, rate, fderiv_id, model]⟩
  refine ⟨hm, boundary_nonempty_of_velocity_subset reflected_image.subset hm, ?_⟩
  refine Set.disjoint_left.mpr fun u hu hv ↦ ?_
  have hp := hu.2
  have hn := hv.2
  simp only [rate, fderiv_id, ContinuousLinearMap.id_apply, model, reflected] at hp hn
  linarith

def integrator (_ u : ℝ) := u

theorem rates (S : Set ℝ) : rateSet integrator id 0 S = S := by
  have h : rate integrator id 0 = id := by
    funext u
    simp [rate, fderiv_id, integrator]
  rw [rateSet, h, image_id]

/-- Both sets of rates are nonempty and bounded. Only the closed
input interval contains a command with nonnegative rate. -/
theorem missing_endpoint :
    IsGreatest (rateSet integrator id 0 (Icc (-1) 0)) 0 ∧
    sSup (rateSet integrator id 0 (Icc (-1) 0)) = 0 ∧
    sSup (rateSet integrator id 0 (Ico (-1) 0)) = 0 ∧
    0 ∉ rateSet integrator id 0 (Ico (-1) 0) ∧
    (boundaryInputs integrator id 0 (Icc (-1) 0)).Nonempty ∧
    boundaryInputs integrator id 0 (Ico (-1) 0) = ∅ := by
  have hm : IsGreatest (rateSet integrator id 0 (Icc (-1) 0)) 0 := by
    rw [rates]
    exact isGreatest_Icc (by norm_num)
  have hs : sSup (rateSet integrator id 0 (Ico (-1) 0)) = 0 := by
    rw [rates, csSup_Ico (by norm_num)]
  have hn : 0 ∉ rateSet integrator id 0 (Ico (-1) 0) := by simp [rates]
  refine ⟨hm, hm.csSup_eq, hs, hn, (boundary_nonempty_iff_max hm).mpr le_rfl, ?_⟩
  rw [← Set.not_nonempty_iff_eq_empty,
    boundary_nonempty_iff_sup (nonempty_Ico.mpr (by norm_num)) (by rw [rates]; exact bddAbove_Ico)]
  simp [hs, hn]

/-- With both intervals compact, the model attains rate 1/4 and the
plant attains 1/2. The model's negative rates are unavailable to the
plant, so the velocity inclusion test does not apply. -/
theorem compact_transfer :
    ¬ velocitySet model 0 box ⊆ velocitySet integrator 0 (Icc 0 (1 / 2)) ∧
    (boundaryInputs integrator id 0 (Icc 0 (1 / 2))).Nonempty := by
  have hmax : IsGreatest (rateSet model id 0 box) (1 / 4) := by
    refine ⟨⟨1 / 2, by norm_num [box], by norm_num [rate, fderiv_id, model]⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    simp only [rate, fderiv_id, ContinuousLinearMap.id_apply, model]
    linarith [hu.2]
  constructor
  · intro h
    obtain ⟨v, hv, hvu⟩ := h (show model 0 0 ∈ velocitySet model 0 box from
      ⟨0, by norm_num [box], rfl⟩)
    simp only [integrator, model] at hvu
    linarith [hv.1]
  · apply boundary_nonempty_of_compact (G := model) (S := box) (y := 0)
    · exact ⟨0, by norm_num⟩
    · exact isCompact_Icc
    · exact continuousOn_id
    · exact ⟨_, hmax.2⟩
    · rw [hmax.csSup_eq, rates, csSup_Icc (by norm_num)]
      norm_num
    · exact separate_commands.1

/-- An input at equality in the mismatch budget has exactly zero
physical rate. The unbuffered model also accepts a failing command. -/
theorem tight_margin :
    let F := fun _ u : ℝ ↦ u - 3 / 8
    1 / 4 ∈ boundaryInputs model id 0 box ∧
    1 / 4 ∉ boundaryInputs F id 0 box ∧
    3 / 8 ∈ boundaryInputs F id 0 box ∧ rate F id 0 (3 / 8) = 0 := by
  intro F
  refine ⟨by norm_num [boundaryInputs, model, rate, fderiv_id, box],
    by norm_num [boundaryInputs, F, rate, fderiv_id, box], ?_, by norm_num [rate, F, fderiv_id]⟩
  apply mem_boundaryInputs_of_margin (G := model) (ε := 1 / 8)
  · norm_num [box]
  · norm_num [model, F, Real.norm_eq_abs]
  · norm_num [rate, fderiv_id, model]

open SafeAutonomyCBF ControlAffineSystem

/-- At level zero the same commands pass the Chapter 2 CBF test and
the first-order boundary row of the affine model. -/
theorem affine_boundary {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (A : ControlAffineSystem E U)
    {b : E → ℝ} {α : ℝ → ℝ} {z : E} (hz : b z = 0) (hα : α 0 = 0) :
    A.safeInputs b α z = boundaryInputs (field A) b z A.inputs := by
  ext u
  simp only [safeInputs, boundaryInputs, cbfValue, hz, hα, add_zero, lieF, lieG,
    ContinuousLinearMap.comp_apply, rate, field, map_add]

end

end BoundaryTransferTests
