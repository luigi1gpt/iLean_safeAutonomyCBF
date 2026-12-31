module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-! # A downstream hard-safety certificate on a physical boundary

Track a one-unit motion with command 1. The actual disturbance cancels
the command. The trajectory remains on x = 1, the safety boundary.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.FreeOCP

namespace IntegralDemo.HardLimits

noncomputable section

def plant : FreeOCP ℝ ℝ Unit Unit Unit where
  sys := {
    f := fun _ ↦ 0
    g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    inputs := (InputBox.scalar (-1) 1).inputs
    closed_inputs := InputBox.isClosed_inputs _
    drift_lip := (LipschitzWith.const _).locallyLipschitz
    gain_lip := (LipschitzWith.const _).locallyLipschitz }
  box := InputBox.scalar (-1) 1
  inputs_eq := rfl
  states := InputBox.scalar 0 3
  X := univ
  t₀ := 0
  initial := 1
  target := 2
  b _ x := x - 1
  smooth _ := contDiff_id.sub contDiff_const
  C _ u _ := u ^ 2
  nonneg _ _ _ := sq_nonneg _

abbrev rows : HardSpec Unit Unit := HardSpec.unitLinear

def ref : plant.Tracking where
  plan := ⟨1, fun t ↦ 1 + t, fun _ ↦ 1⟩
  time := zero_lt_one
  w _ := -1
  high _ := plant.hardInputs rows 1

def held : Plan ℝ ℝ := ⟨1, fun _ ↦ 1, fun _ ↦ 1⟩

theorem execution : ref.Execution held := by
  refine ⟨rfl, rfl, ?_⟩
  intro t _
  simpa [Tracking.field, ControlAffineSystem.closedLoop, held, plant, ref] using!
    (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (1 : ℝ))

theorem margin (t : ℝ) (j : HardRow Unit Unit) :
    ‖plant.hardGradient rows j t 1‖ * 1 ≤ plant.hardValue rows j t 1 1 := by
  rw [rows, plant.hardValue_unitLinear, plant.hardGradient_unitLinear]
  have hd := hasFDerivAt_id (𝕜 := ℝ) (1 : ℝ)
  rcases j with _ | _ | _
  · change ‖fderiv ℝ (fun y : ℝ ↦ y - 1) 1‖ * 1 ≤
      fderiv ℝ (fun y : ℝ ↦ y - 1) 1 (0 + 1) + (1 - 1)
    erw [(hd.sub_const 1).fderiv]
    norm_num [ContinuousLinearMap.norm_id]
  · change ‖fderiv ℝ (fun y : ℝ ↦ 3 - y) 1‖ * 1 ≤
      fderiv ℝ (fun y : ℝ ↦ 3 - y) 1 (0 + 1) + (3 - 1)
    erw [(hd.const_sub 3).fderiv]
    norm_num [ContinuousLinearMap.norm_id]
  · change ‖fderiv ℝ (fun y : ℝ ↦ y - 0) 1‖ * 1 ≤
      fderiv ℝ (fun y : ℝ ↦ y - 0) 1 (0 + 1) + (1 - 0)
    erw [(hd.sub_const 0).fderiv]
    norm_num [ContinuousLinearMap.norm_id]

theorem joint (t : ℝ) : (1 : ℝ) ∈ plant.hardInputs rows 1 t 1 :=
  ⟨InputBox.mem_scalar.mpr (by norm_num), margin t⟩

theorem all_disturbances (t z : ℝ) (hz : ‖z‖ ≤ 1) (j : HardRow Unit Unit) :
    0 ≤ plant.hardValue rows j t 1 1 + plant.hardGradient rows j t 1 z :=
  ((plant.mem_hardInputs_iff_forall rows zero_le_one _ _ _).mp (joint t)).2 z hz j

theorem smaller (M t : ℝ) (h : M ≤ 1) : (1 : ℝ) ∈ plant.hardInputs rows M t 1 :=
  plant.hardInputs_antitone rows t 1 h (joint t)

theorem safe : ref.Physical held :=
  execution.physical_of_unitLinear (M := fun _ ↦ 1) (fun _ ↦ by norm_num [plant])
    (InputBox.mem_scalar.mpr (by norm_num [plant])) (fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ by norm_num [ref]) (fun t _ ↦ joint t)

end

end IntegralDemo.HardLimits
