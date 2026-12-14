module

import ILeanSafeAutonomyCBF

/-! # A downstream application of the public CBF API

A tank drains at unit rate. Inflow u belongs to [0, 1], so x' = -1 + u.
Choosing u = 1 balances the outflow even at the boundary x = 0.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

#check ControlAffineSystem.IsCBFWith.forwardInvariant
#check IsForwardInvariant.exists_safe_solution
#check IsForwardInvariant.inter

namespace Tank

noncomputable section

def plant : ControlAffineSystem ℝ ℝ where
  f := fun _ ↦ -1
  g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  inputs := Icc 0 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem full_inflow (z : ℝ) (hz : z ∈ safeSet id) :
    (1 : ℝ) ∈ plant.safeInputs id id z := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  simpa [cbfValue, lieF, lieG, plant, fderiv_id] using (show 0 ≤ z from hz)

theorem barrier : plant.IsCBFWith id id := by
  refine ⟨contDiff_id, Or.inr ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
    strictMono_id.strictMonoOn _, rfl⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨hadm, hsafe⟩ := full_inflow z hz
    exact le_iSup_of_le (⟨1, hadm⟩ : plant.inputs) (EReal.coe_nonneg.mpr hsafe)
  · intro z _ h
    have h1 := DFunLike.congr_fun h 1
    simp [lieG, plant, fderiv_id] at h1

theorem invariant : IsForwardInvariant (plant.closedLoop fun _ ↦ 1) (safeSet id) :=
  barrier.forwardInvariant (LipschitzWith.const (1 : ℝ)).locallyLipschitz
    (fun _ _ ↦ full_inflow)

theorem complete : IsForwardComplete (plant.closedLoop fun _ ↦ 1) := by
  intro z
  refine ⟨fun _ ↦ z, ?_, rfl⟩
  intro t _
  simpa [closedLoop, plant] using (hasDerivAt_const t z).hasDerivWithinAt (s := Ici 0)

theorem exists_nonnegative_solution (z : ℝ) (hz : 0 ≤ z) :
    ∃ x, IsSolution (plant.closedLoop fun _ ↦ 1) x ∧ x 0 = z ∧
      ∀ t : ℝ, 0 ≤ t → 0 ≤ x t :=
  invariant.exists_safe_solution complete hz

end

end Tank
