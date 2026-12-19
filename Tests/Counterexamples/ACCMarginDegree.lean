module

import Examples.ACCExactDegree
import all Tests.Counterexamples.ACCCandidate
import Mathlib.Tactic.NormNum

/-! # Counterexample 78: the exact ACC margin can lose relative degree one

Use the vehicle of counterexample 66 with a different pair of gains and
state. The cancellation occurs strictly inside the feasible region, including
the speed limit (4.35). It refutes a degree claim, not boundary regularity.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)
open Examples.ACCResistance
open ACCCandidate (car)

namespace Counterexamples.ACCMarginDegree

noncomputable section

def state : ℝ × ℝ := (8, 101)
def k : ℝ := 9 / 100

theorem moving : 0 < state.1 := by norm_num [state]
theorem positive : 0 < k := by norm_num [k]

theorem levels :
    gap car.l₀ state = 100 ∧
    car.system.autonomousPsi (gap car.l₀) (gains k k) 1 state = 2 ∧
    car.margin k k state = 91 / 20 ∧ car.reduced k k state = 71 / 20 ∧
    car.candidate k k state = 737 / 200 ∧ state.1 < car.speedLimit k k := by
  rw [car.first]
  norm_num [Model.margin, Model.cap, Model.resistance, Real.sign_of_pos, Model.reduced,
    Model.candidate, Model.speedLimit, k, car, state, rel, gap, ratio]

theorem forces : (0 : ℝ) ∈ car.system.inputs ∧ (1 : ℝ) ∈ car.system.inputs := by
  refine ⟨?_, ACCCandidate.legal⟩
  rw [car.force_iff]
  norm_num [car]

theorem original (t : ℝ) :
    state ∈ car.system.hocbfRegion (output car.l₀) (gains k k) 2 t ∧
    (0 : ℝ) ∈ car.system.hocbfInputs (output car.l₀) (gains k k) 2 (t, state) := by
  rw [car.region_iff, mem_hocbfInputs_iff, (car.values k k t moving 0).1]
  refine ⟨?_, forces.1, ?_⟩ <;>
    norm_num [Model.cap, Model.resistance, Real.sign_of_pos, k, car, state, rel, gap]

/-- The exact row has zero control coefficient. The two conservative
coefficients remain nonzero, even with the same state and physical force. -/
theorem coefficients :
    car.system.lieG (car.margin k k) state = 0 ∧
    car.system.lieG (car.reduced k k) state 1 = -(9 / 50) ∧
    car.system.lieG (car.normalized k k) state 1 = -1 := by
  rw [car.margin_degenerate k k moving, car.reduced_input, car.normalized_input]
  norm_num [car, state, k]

/-- In the library's exact (4.26), the residual changes by one between
two admissible forces independently of the auxiliary gain. -/
theorem residual (α : ℝ → ℝ) :
    car.system.highFeasibilityResidual (gap car.l₀) (gains k k) 1 car.lower α state 1 -
      car.system.highFeasibilityResidual (gap car.l₀) (gains k k) 1 car.lower α state 0 = 1 := by
  rw [car.high_residual_diff k k moving]
  norm_num [car, state, k]

/-- No positive rescaling of the exact row can restore coefficient
matching. This covers division by the gain sum in particular. -/
theorem no_matching (α : ℝ → ℝ) (σ t : ℝ) :
    ¬ ∃ c : ℝ, ∀ u ∈ car.system.inputs,
      σ * car.system.cbfValue (car.margin k k) α state u =
        car.system.hocbfValue (output car.l₀) (gains k k) 2 (t, state) u + c := by
  rintro ⟨c, hc⟩
  have h₀ := hc 0 forces.1
  have h₁ := hc 1 forces.2
  rw [cbfValue, coefficients.1, zero_apply] at h₀ h₁
  have h := h₁.symm.trans h₀
  rw [(car.values k k t moving 1).1, (car.values k k t moving 0).1, add_left_inj,
    sub_right_inj] at h
  norm_num [car] at h

theorem no_degree {X : Set (ℝ × ℝ)} (hx : state ∈ X) :
    ¬ car.system.HasRelativeDegreeOn (car.margin k k) X 1 ∧
    ¬ car.system.HasRelativeDegreeOn
      (car.system.highFeasibilityBarrier (gap car.l₀) (gains k k) 1 car.lower) X 1 := by
  refine ⟨fun h ↦ (hasRelativeDegreeOn_one_iff.mp h).2.2 state hx coefficients.1, ?_⟩
  intro h
  exact (hasRelativeDegreeOn_one_iff.mp h).2.2 state hx
    ((car.high_margin_input k k moving).trans coefficients.1)

theorem counterexample78 :
    0 < k ∧ 0 < state.1 ∧ state.1 < car.speedLimit k k ∧
    0 < car.margin k k state ∧ 0 < car.reduced k k state ∧
    state ∈ car.system.hocbfRegion (output car.l₀) (gains k k) 2 0 ∧
    (0 : ℝ) ∈ car.system.hocbfInputs (output car.l₀) (gains k k) 2 (0, state) ∧
    car.system.lieG (car.margin k k) state = 0 ∧
    (∀ X : Set (ℝ × ℝ), state ∈ X → ¬ car.system.HasRelativeDegreeOn (car.margin k k) X 1) ∧
    car.system.HasRelativeDegreeOn (car.reduced k k) univ 1 ∧
    car.system.HasRelativeDegreeOn (car.normalized k k) univ 1 ∧
    (∀ α : ℝ → ℝ, ∃ u ∈ car.system.inputs, ∃ v ∈ car.system.inputs,
      car.system.highFeasibilityResidual (gap car.l₀) (gains k k) 1 car.lower α state u ≠
        car.system.highFeasibilityResidual (gap car.l₀) (gains k k) 1 car.lower α state v) := by
  refine ⟨positive, moving, levels.2.2.2.2.2, ?_, ?_, (original 0).1, (original 0).2,
    coefficients.1, fun _ hx ↦ (no_degree hx).1, car.reduced_degree k k positive positive,
    car.normalized_degree k k, fun α ↦ ⟨1, forces.2, 0, forces.1, ?_⟩⟩
  · rw [levels.2.2.1]
    norm_num
  · rw [levels.2.2.2.1]
    norm_num
  · rw [← sub_ne_zero, residual]
    exact one_ne_zero

end

end Counterexamples.ACCMarginDegree
