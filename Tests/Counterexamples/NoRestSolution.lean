module

import Examples.UnknownACC
import ILeanSafeAutonomyCBF.EventDriven.GapRest
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample 168: no classical hold from rest under an admissible force

Both (7.33) and (7.34) use the literal signed resistance. A smooth
positive-speed extension gives a different acceleration at zero.
The solution concept here enforces the ODE at the initial time.
-/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.ModelMatching
open Examples.ACCResistance Examples.UnknownACC

namespace Counterexamples.NoRestSolution

noncomputable section

def car : Model where
  mass := 1
  vp := 1
  l₀ := 1
  gravity := 10
  cd := 1
  ca := 1
  f₀ := 1
  f₁ := 1
  f₂ := 1
  mass_pos := by norm_num
  lead_nonneg := by norm_num
  distance_pos := by norm_num
  gravity_pos := by norm_num
  cd_pos := by norm_num
  ca_pos := by norm_num
  coulomb_pos := by norm_num
  viscous_pos := by norm_num
  drag_pos := by norm_num

/-- For this plant the two signed equations agree for every frozen force. -/
theorem identical (u : ℝ) :
    (fun p : ℝ × (ℝ × ℝ) ↦ adaptive car 0 0 p.2 u) =
    (fun p ↦ plant car 0 0 1 p.2 u) := by
  funext p
  simp [plant, adaptive, car]
  ring

/-- The scalar obstruction holds even without an equation at the final time. -/
theorem no_scalar_hold {T : ℝ} (hT : 0 < T) :
    ¬ ∃ v : ℝ → ℝ, v 0 = 0 ∧ IsSolutionOn
      (fun p ↦ 1 / 2 - (Real.sign p.2 + p.2 + p.2 ^ 2)) v (Ico 0 T) := by
  rintro ⟨v, hv, run⟩
  let g : ℝ → ℝ := fun w ↦ 1 / 2 - w - w ^ 2
  have hg : ContinuousAt g 0 := by unfold g; fun_prop
  have balance : g 0 = 0 := by
    apply EventDriven.Gap.signed_rest_balance hT zero_lt_one hg hv
    intro t ht
    change HasDerivWithinAt v (g (v t) - 1 * Real.sign (v t)) _ _
    rw [show g (v t) - 1 * Real.sign (v t) =
      1 / 2 - (Real.sign (v t) + v t + v t ^ 2) by unfold g; ring]
    exact run t ht
  norm_num [g] at balance

theorem rest_iff {T : ℝ} (hT : 0 < T) (u : ℝ) :
    (∃ x : ℝ → ℝ × ℝ, x 0 = (0, 2) ∧
      IsSolutionOn (fun p ↦ plant car 0 0 1 p.2 u) x (Icc 0 T)) ↔ u = 0 := by
  let g : ℝ → ℝ := fun v ↦ u - v - v ^ 2
  have hg : ContinuousAt g 0 := by unfold g; fun_prop
  have h : (fun p : ℝ × (ℝ × ℝ) ↦ plant car 0 0 1 p.2 u) =
      (fun p ↦ (g p.2.1 - 1 * Real.sign p.2.1, 1 - p.2.1)) := by
    funext p
    simp [plant, Model.resistance, car, g]
    ring
  rw [h, EventDriven.Gap.signed_gap_rest_iff hT zero_lt_one hg]
  simp [g]

/-- At the same initial state and force, the positive-speed limit agrees
with the extended field and differs from the literal acceleration. -/
theorem mismatch :
    (plant car 0 0 1 (0, 2) (1 / 2)).1 = 1 / 2 ∧
    (field (model car 0 0) (0, 2) (1 / 2)).1 = -(1 / 2) ∧
    Tendsto (fun v ↦ (plant car 0 0 1 (v, 2) (1 / 2)).1) (𝓝[>] 0) (𝓝 (-(1 / 2))) := by
  refine ⟨by norm_num [plant, car, Model.resistance], ?_, ?_⟩
  · norm_num [field, model, Model.system, Model.movingResistance, car]
  · have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub car.resistance_at_rest.2
    norm_num [plant, car] at h ⊢
    exact h

/-- A positive gap reserve and an admissible force do not imply a single
classical segment of positive length. -/
theorem counterexample168 {T : ℝ} (hT : 0 < T) :
    car.l₀ < 2 ∧ (1 / 2 : ℝ) ∈ (model car 0 0).inputs ∧
    ¬ (∃ x : ℝ → ℝ × ℝ, x 0 = (0, 2) ∧
      IsSolutionOn (fun p ↦ plant car 0 0 1 p.2 (1 / 2)) x (Icc 0 T)) ∧
    ¬ (∃ x : ℝ → ℝ × ℝ, x 0 = (0, 2) ∧
      IsSolutionOn (fun p ↦ adaptive car 0 0 p.2 (1 / 2)) x (Icc 0 T)) := by
  rw [force, identical, rest_iff hT]
  norm_num [car]

/-- A common trajectory from rest satisfies both fields at zero force. -/
theorem balanced {T : ℝ} (hT : 0 < T) :
    (0 : ℝ) ∈ (model car 0 0).inputs ∧ ∃ x : ℝ → ℝ × ℝ, x 0 = (0, 2) ∧
      IsSolutionOn (fun p ↦ plant car 0 0 1 p.2 0) x (Icc 0 T) ∧
      IsSolutionOn (fun p ↦ adaptive car 0 0 p.2 0) x (Icc 0 T) := by
  rw [force, identical]
  obtain ⟨x, hx, run⟩ := (rest_iff hT 0).mpr rfl
  exact ⟨by norm_num [car], x, hx, run, run⟩

end

end Counterexamples.NoRestSolution
