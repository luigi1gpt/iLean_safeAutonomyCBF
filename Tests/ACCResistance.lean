module

import Examples.ACCResistance
import Mathlib.Tactic.NormNum

/-! # Example 4.3 at equality, at positive slack, and at rest

These are exact test parameters, not parameters estimated from a vehicle.
At v = 1 resistance per unit mass is 1/2 and the acceleration limits are ±1.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)
open Examples.ACCResistance

namespace ACCResistanceTests

noncomputable section

def car (M : ℝ) (hM : 0 < M) : Model where
  mass := M
  vp := 0
  l₀ := 1
  gravity := 10
  cd := 0.1
  ca := 0.1
  f₀ := M / 6
  f₁ := M / 6
  f₂ := M / 6
  mass_pos := hM
  lead_nonneg := le_rfl
  distance_pos := one_pos
  gravity_pos := by norm_num
  cd_pos := by norm_num
  ca_pos := by norm_num
  coulomb_pos := div_pos hM (by norm_num)
  viscous_pos := div_pos hM (by norm_num)
  drag_pos := div_pos hM (by norm_num)

def A := car 2 zero_lt_two

theorem moving :
    A.system.HasRelativeDegreeOn (gap A.l₀) univ 2 ∧
    (1, 6) ∈ safeSet (gap A.l₀) ∧
    A.system.f (1, 6) + A.system.g (1, 6) 2 = (1/2, -1) ∧
    A.effort 1 2 = 1/4 := by
  refine ⟨A.degree, A.distance.mpr (by norm_num [A, car]), ?_, ?_⟩
  · rw [A.dynamics (by norm_num)]
    norm_num [Model.acceleration, Model.resistance, rel, A, car]
  · rw [A.effort_eq (x := (1, 6)) (by norm_num), A.dynamics (by norm_num)]
    norm_num [Model.acceleration, Model.resistance, A, car]

/-- This discrepancy prevents using the smooth extension at rest. -/
theorem rest :
    A.acceleration 0 0 = 0 ∧ (A.system.f (0, 1)).1 = -1/6 ∧
    ¬ LocallyLipschitz (fun x : ℝ × ℝ ↦ (-A.resistance x.1 / A.mass, rel A.vp x)) := by
  refine ⟨?_, ?_, A.literal_drift_not_locallyLipschitz⟩ <;>
    norm_num [Model.acceleration, Model.resistance, Model.system, Model.movingResistance, A, car]

/-- Both hard rows admit precisely the maximum-braking input at the threshold. -/
theorem threshold (t : ℝ) :
    (1, 5/3) ∈ A.system.hocbfRegion (output A.l₀) (gains (3/2) 1) 2 t ∧
    A.cap (3/2) 1 (1, 5/3) = -1 ∧
    A.system.bookInputs (output A.l₀) (gains (3/2) 1) 2 (t, 1, 5/3) = {-2} ∧
    A.system.hocbfInputs (output A.l₀) (gains (3/2) 1) 2 (t, 1, 5/3) = {-2} := by
  rw [A.region_iff, A.inputs_eq _ _ _ (by norm_num), A.inputs _ _ _ (by norm_num)]
  norm_num [Model.cap, Model.lower, Model.upper, Model.resistance, A, car, rel, gap]

theorem full_interval (t : ℝ) :
    A.system.hocbfInputs (output A.l₀) (gains (1/2) 1) 2 (t, 1, 6) = Icc (-2) 2 := by
  rw [A.inputs _ _ _ (by norm_num)]
  norm_num [Model.cap, Model.lower, Model.upper, Model.resistance, A, car, rel, gap]

end

end ACCResistanceTests
