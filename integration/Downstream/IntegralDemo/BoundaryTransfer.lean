module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A conservative actuator model with the same applied command

At the boundary of the nonnegative half-line, the model requires twice
the minimum safe physical command. The output comparison is only needed
on that smaller interval. Both trajectories start at zero.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching

namespace IntegralDemo.BoundaryTransfer

noncomputable section

def model : ControlAffineSystem ℝ ℝ where
  f _ := -(1 / 4)
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := Icc (-(1 / 2)) (1 / 2)
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def plant (_ u : ℝ) := 2 * u - 1 / 4

theorem model_rate (y u : ℝ) : rate (field model) id y u = u - 1 / 4 := by
  simp [rate, fderiv_id, field, model, sub_eq_neg_add]

theorem plant_rate (x u : ℝ) : rate plant id x u = 2 * u - 1 / 4 := by
  simp [rate, fderiv_id, plant]

theorem model_interval (y : ℝ) :
    boundaryInputs (field model) id y model.inputs = Icc (1 / 4) (1 / 2) := by
  ext u
  rw [boundaryInputs, mem_ofPred_eq, model_rate, mem_Icc]
  change (u ∈ Icc (-(1 / 2)) (1 / 2) ∧ _) ↔ _
  exact ⟨fun h ↦ ⟨sub_nonneg.mp h.2, h.1.2⟩,
    fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, sub_nonneg.mpr h.1⟩⟩

theorem plant_interval (x : ℝ) :
    boundaryInputs plant id x model.inputs = Icc (1 / 8) (1 / 2) := by
  ext u
  rw [boundaryInputs, mem_ofPred_eq, plant_rate, mem_Icc]
  change (u ∈ Icc (-(1 / 2)) (1 / 2) ∧ _) ↔ _
  exact ⟨fun h ↦ ⟨by linarith [h.2], h.1.2⟩,
    fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, by linarith [h.1]⟩⟩

/-- The rate comparison holds on the model's accepted commands even though
it reverses for negative inputs. The physical command 1/8 is excluded. -/
theorem conservative (x y : ℝ) :
    boundaryInputs (field model) id y model.inputs ⊂ boundaryInputs plant id x model.inputs := by
  constructor
  · apply boundaryInputs_subset_of_rate (Subset.refl _)
    intro u hu
    rw [model_interval] at hu
    rw [model_rate, plant_rate]
    linarith [hu.1]
  · intro h
    rw [model_interval, plant_interval] at h
    have := h (show (1 / 8 : ℝ) ∈ Icc (1 / 8) (1 / 2) by norm_num)
    norm_num at this

def physical (u : ℝ) := fun t : ℝ ↦ (2 * u - 1 / 4) * t
def predicted (u : ℝ) := fun t : ℝ ↦ (u - 1 / 4) * t

theorem run {u : ℝ} (hu : u ∈ model.inputs) :
    IsJointRunOn plant model (fun _ ↦ u) (physical u) (predicted u) (Ici 0) := by
  refine ⟨fun _ _ ↦ hu, ?_, ?_⟩
  · intro t _
    unfold physical
    simpa [plant] using
      ((hasDerivAt_id' t).const_mul (2 * u - 1 / 4)).hasDerivWithinAt (s := Ici 0)
  · intro t _
    unfold predicted
    simpa [ControlAffineSystem.closedLoop, model, sub_eq_neg_add] using
      ((hasDerivAt_id' t).const_mul (u - 1 / 4)).hasDerivWithinAt (s := Ici 0)

/-- Every held command in the model interval has a nonnegative physical
output derivative, including the right derivative at the initial boundary. -/
theorem transferred {u t : ℝ} (hu : u ∈ Icc (1 / 4) (1 / 2)) (ht : 0 ≤ t) :
    0 ≤ derivWithin (id ∘ physical u) (Ici 0) t := by
  have hm : u ∈ boundaryInputs (field model) id 0 model.inputs := by
    rwa [model_interval]
  have hd := uniqueDiffOn_Ici (0 : ℝ) t ht
  apply (run hm.1).boundary_deriv ht hd differentiableAt_id differentiableAt_id
    (conservative _ _).1
  have dy := (run hm.1).model t ht
  change 0 ≤ derivWithin (predicted u) (Ici 0) t
  rw [dy.derivWithin hd]
  simpa [ControlAffineSystem.closedLoop, model, sub_eq_neg_add] using sub_nonneg.mpr hu.1

/-- The least accepted command keeps the model at zero while the plant
moves into the interior. Safety here follows from the explicit solution. -/
theorem least_command :
    IsJointRunOn plant model (fun _ ↦ 1 / 4) (physical (1 / 4)) (predicted (1 / 4)) (Ici 0) ∧
    ∀ t ≥ 0, predicted (1 / 4) t = 0 ∧ physical (1 / 4) t = t / 4 ∧
      0 ≤ physical (1 / 4) t ∧ 0 ≤ derivWithin (id ∘ physical (1 / 4)) (Ici 0) t := by
  refine ⟨run (by norm_num [model]), fun t ht ↦ ⟨?_, ?_, ?_, transferred (by norm_num) ht⟩⟩
  · simp [predicted]
  · norm_num [physical, div_eq_mul_inv, mul_comm]
  · exact mul_nonneg (by norm_num) ht

end

end IntegralDemo.BoundaryTransfer
