module

import ILeanSafeAutonomyCBF.Dynamics.BoundaryTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexample 157. Equal ambient velocity ranges can hide a restricted-input failure

With output `id` at zero, the model has a positive attainable rate, but every
physical input in the same closed interval gives a strictly negative rate.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching

namespace Counterexamples.RestrictedCubic

noncomputable section

def plant (_x u : ℝ) : ℝ := u ^ 3 - 1/4

def model : ControlAffineSystem ℝ ℝ where
  f _ := -1/4
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := Icc (-1/2) (1/2)
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem model_field (x u : ℝ) : field model x u = u - 1/4 := by
  change -1/4 + u = u - 1/4
  rw [neg_div, add_comm, sub_eq_add_neg]

theorem reference (x : ℝ) : plant x 0 = model.f x := by
  norm_num [plant, model]

theorem plant_range (x : ℝ) : range (plant x) = univ := by
  apply range_eq_univ.mpr
  intro v
  suffices ∃ u : ℝ, u ^ 3 = v + 1/4 by
    obtain ⟨u, hu⟩ := this
    exact ⟨u, by rw [plant, hu, add_sub_cancel_right]⟩
  rcases le_total 0 (v + 1/4) with h | h
  · exact ⟨_, Real.rpow_inv_natCast_pow h (by decide : (3 : ℕ) ≠ 0)⟩
  · refine ⟨-((-(v + 1/4)) ^ ((3 : ℝ)⁻¹)), ?_⟩
    rw [Odd.neg_pow (by decide : Odd 3)]
    have hr := Real.rpow_inv_natCast_pow (neg_nonneg.mpr h) (by decide : (3 : ℕ) ≠ 0)
    simpa using congrArg Neg.neg hr

theorem model_range (x : ℝ) : range (field model x) = univ := by
  apply range_eq_univ.mpr
  exact fun v ↦ ⟨v + 1/4, by rw [model_field, add_sub_cancel_right]⟩

theorem degree : HasInputDegreeOn plant id univ 1 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    exact differentiableAt_id
  · intro i hi
    omega
  · intro z _
    refine ⟨1, ?_⟩
    change rate plant id z 1 ≠ rate plant id z 0
    norm_num [rate, fderiv_id, plant]

theorem matching : MatchesOutput plant model id univ univ 1 :=
  of_velocity_range degree reference fun x _ ↦ (plant_range x).trans (model_range x).symm

theorem endpoint : (1/2 : ℝ) ∈ model.inputs := by
  norm_num [model]

theorem plant_max : IsGreatest (rateSet plant id 0 model.inputs) (-1/8) := by
  refine ⟨⟨1/2, endpoint, ?_⟩, ?_⟩
  · norm_num [rate, fderiv_id, plant]
  · rintro _ ⟨u, hu, rfl⟩
    have cubed : u ^ 3 ≤ (1/2 : ℝ) ^ 3 := (Odd.pow_le_pow (by decide : Odd 3)).mpr hu.2
    simp only [rate, fderiv_id, ContinuousLinearMap.id_apply, plant]
    linarith

theorem model_max : IsGreatest (rateSet (field model) id 0 model.inputs) (1/4) := by
  refine ⟨⟨1/2, endpoint, ?_⟩, ?_⟩
  · norm_num [rate, fderiv_id, model_field]
  · rintro _ ⟨u, hu, rfl⟩
    simp only [rate, fderiv_id, ContinuousLinearMap.id_apply, model_field]
    linarith [show u ≤ 1/2 from hu.2]

theorem model_safe : boundaryInputs (field model) id 0 model.inputs = Icc (1/4) (1/2) := by
  ext u
  change ((-1/2 ≤ u ∧ u ≤ 1/2) ∧ 0 ≤ rate (field model) id 0 u) ↔ 1/4 ≤ u ∧ u ≤ 1/2
  simp only [rate, fderiv_id, ContinuousLinearMap.id_apply, model_field, sub_nonneg]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, h.1⟩⟩

theorem plant_empty : boundaryInputs plant id 0 model.inputs = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro u ⟨hu, hs⟩
  have h := plant_max.2 ⟨u, hu, rfl⟩
  exact (by norm_num : (-1/8 : ℝ) < 0).not_ge (hs.trans h)

theorem no_inclusion :
    ¬ velocitySet (field model) 0 model.inputs ⊆ velocitySet plant 0 model.inputs := by
  intro incl
  obtain ⟨v, hv, he⟩ := incl ⟨1/2, endpoint, rfl⟩
  have h := plant_max.2 ⟨v, hv, rfl⟩
  norm_num [rate, fderiv_id, he, model_field] at h

/-- All hypotheses for ambient degree transfer hold at every state.
At the boundary, the physical system cannot even substitute a different command. -/
theorem counterexample157 :
    (∀ x, plant x 0 = model.f x) ∧
    (∀ x, range (plant x) = univ ∧ range (field model x) = univ) ∧
    MatchesOutput plant model id univ univ 1 ∧
    IsGreatest (rateSet plant id 0 model.inputs) (-1/8) ∧
    IsGreatest (rateSet (field model) id 0 model.inputs) (1/4) ∧
    boundaryInputs (field model) id 0 model.inputs = Icc (1/4) (1/2) ∧
    (boundaryInputs (field model) id 0 model.inputs).Nonempty ∧
    boundaryInputs plant id 0 model.inputs = ∅ ∧
    ¬ velocitySet (field model) 0 model.inputs ⊆ velocitySet plant 0 model.inputs :=
  ⟨reference, fun x ↦ ⟨plant_range x, model_range x⟩, matching, plant_max, model_max,
    model_safe, by rw [model_safe]; exact nonempty_Icc.mpr (by norm_num), plant_empty,
    no_inclusion⟩

end

end Counterexamples.RestrictedCubic
