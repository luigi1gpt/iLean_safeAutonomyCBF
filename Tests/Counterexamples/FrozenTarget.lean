module

import ILeanSafeAutonomyCBF.OptimalControl.TripStationarity
import ILeanSafeAutonomyCBF.OptimalControl.PhysicalTracking
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 171. Freezing the moving state reference in (8.23)

The plan is optimal, the actual input is admissible, and the disturbance
and slack vanish. This tests a differential implication for accepted inputs,
not an assertion about the output of an optimizer.
-/

open SafeAutonomyCBF Set

namespace Counterexamples.FrozenTarget

noncomputable section

def P := QuadraticTrip.P (fun _ ↦ 0) (fun _ ↦ le_rfl) 2

def D : P.Tracking where
  plan := QuadraticTrip.trip 1
  time := one_pos
  high _ _ _ := univ

def actual : Plan ℝ ℝ := ⟨1, fun t ↦ t / 2, fun _ ↦ 1 / 2⟩

def V (t x : ℝ) := (x - t) ^ 2

def frozen (t : ℝ) :=
  deriv (V t) (actual.x t) * actual.u t + V t (actual.x t)

theorem plan_optimal : P.IsOptimal 1 D.plan ∧ ∀ t, D.plan.x t = t := by
  exact ⟨QuadraticTrip.unit_optimal (by norm_num), fun t ↦ by simp [D, QuadraticTrip.trip]⟩

theorem accepted (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    frozen t = -t / 2 + t ^ 2 / 4 ∧ frozen t ≤ 0 := by
  have hf := ((hasDerivAt_id' (actual.x t)).sub_const t).fun_pow 2
  have he : frozen t = -t / 2 + t ^ 2 / 4 := by
    unfold frozen V
    rw [hf.deriv]
    simp only [actual]
    ring
  exact ⟨he, he.le.trans (by nlinarith only [ht.1, mul_le_mul_of_nonneg_left ht.2 ht.1])⟩

theorem true_rate (t : ℝ) :
    HasDerivAt (fun s ↦ V s (actual.x s)) (t / 2) t := by
  have h := (((hasDerivAt_id' t).div_const 2).sub (hasDerivAt_id' t)).fun_pow 2
  convert h using 1 <;> norm_num [V, actual, Pi.sub_apply]
  ring

theorem fails (t : ℝ) (ht : 0 < t) :
    0 < deriv (fun s ↦ V s (actual.x s)) t + V t (actual.x t) := by
  rw [(true_rate t).deriv]
  exact add_pos_of_pos_of_nonneg (half_pos ht) (sq_nonneg _)

theorem at_one :
    frozen 1 = -1 / 4 ∧ deriv (fun s ↦ V s (actual.x s)) 1 + V 1 (actual.x 1) = 3 / 4 := by
  rw [(accepted 1 (right_mem_Icc.mpr zero_le_one)).1, (true_rate 1).deriv]
  norm_num [V, actual]

theorem physical : D.Physical actual := by
  refine ⟨⟨rfl, by norm_num [actual, P, QuadraticTrip.P], ?_⟩,
    fun _ _ ↦ InputBox.mem_scalar.mpr (by norm_num [actual]), fun _ _ ↦ mem_univ _, ?_, ?_⟩
  · intro t _
    simpa [FreeOCP.Tracking.field, ControlAffineSystem.closedLoop, D, P, QuadraticTrip.P,
      QuadraticTrip.model, actual] using
      ((hasDerivAt_id' t).div_const 2).hasDerivWithinAt (s := Icc 0 1)
  · intro t ht
    change t ∈ Icc (0 : ℝ) 1 at ht
    exact InputBox.mem_scalar.mpr (show -2 ≤ t / 2 ∧ t / 2 ≤ 2 by
      constructor <;> linarith [ht.1, ht.2])
  · intro _ t ht
    change t ∈ Icc (0 : ℝ) 1 at ht
    change 0 ≤ t / 2 + 1
    linarith [ht.1]

/-- Counterexample 171: the frozen test with ε = 1, δ = 0 passes everywhere
but the true CLF inequality fails at every strictly positive time. -/
theorem counterexample171 :
    P.IsOptimal 1 D.plan ∧ (∀ t, D.plan.x t = t) ∧
    D.Physical actual ∧ (∀ t, D.w t = 0) ∧ V 0 (actual.x 0) = 0 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, frozen t ≤ 0) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun s ↦ V s (actual.x s)) (t / 2) t ∧
      0 < deriv (fun s ↦ V s (actual.x s)) t + V t (actual.x t)) ∧
    frozen 1 = -1 / 4 ∧ deriv (fun s ↦ V s (actual.x s)) 1 + V 1 (actual.x 1) = 3 / 4 :=
  ⟨plan_optimal.1, plan_optimal.2, physical, fun _ ↦ rfl, by norm_num [V, actual],
    fun t ht ↦ (accepted t ht).2, fun t ht ↦ ⟨true_rate t, fails t ht.1⟩, at_one⟩

end

end Counterexamples.FrozenTarget
