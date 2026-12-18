module

import Examples.ACCFeasibility
import ILeanSafeAutonomyCBF.Feasibility.Zero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Examples 4.1 and 4.2. Penalties at the ACC initial state

Pointwise checks for the constant lead speed model (2.8). These bounds do
not assert feasibility later along a trajectory or reproduce the simulation.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.ACC Examples.ACC.Book

namespace ACCPenalty

noncomputable section

abbrev car := sys vp (-limit) limit

def squareGain (_ : ℕ) (r : ℝ) := r ^ 2

/-- Example 4.1. The second drift derivative vanishes everywhere. -/
theorem hypotheses :
    car.HasRelativeDegreeOn (gap δ) univ 2 ∧ (0 : ℝ) ∈ car.inputs ∧
    car.iteratedLieF (gap δ) 2 = 0 := by
  refine ⟨degree vp (-limit) limit δ, ?_, ?_⟩
  · change (0 : ℝ) ∈ Icc (-limit) limit
    norm_num [limit]
  · change car.lieF (car.lieF (gap δ)) = 0
    rw [car, lieF_gap, lieF_rel]

theorem example_4_1 (α : ℕ → ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ → ℝ, (∀ i < 2, p i ∈ Ico 0 ε) ∧
      car.PenaltyCompatibleOn (gap δ) α 2 univ p := by
  obtain ⟨hd, hi, hf⟩ := hypotheses
  exact exists_nonneg_penalty_of_zero_input hd hi (fun _ _ ↦ by rw [hf]; exact le_rfl) α hε

/-- Even unequal weights must meet this positive threshold on the first
weight to retain the book's initial speed and separation. -/
theorem initial_iff (p : ℕ → ℝ) (t : ℝ) :
    initial ∈ car.hocbfRegion (output δ) (penaltyGain p squareGain) 2 t ↔
      611 / 810000 ≤ p 0 := by
  rw [car, region_iff]
  norm_num [gap, rel, initial, δ, vp, penaltyGain, squareGain]
  constructor <;> intro h <;> linarith

/-- At zero weight the input works at this state, but the state is excluded
from the corresponding initial region. -/
theorem zero_at_initial (t : ℝ) :
    ((0 : ℝ) ∈ car.hocbfInputs (output δ) (penaltyGain 0 squareGain) 2 (t, initial) ∧
      0 ≤ car.autonomousValue (gap δ) (penaltyGain 0 squareGain) 2 initial 0) ∧
    initial ∉ car.hocbfRegion (output δ) (penaltyGain 0 squareGain) 2 t := by
  obtain ⟨_, hi, hf⟩ := hypotheses
  refine ⟨zero_penalty_of_zero_input hi (by rw [hf]; exact le_rfl), ?_⟩
  rw [initial_iff]
  norm_num

private theorem bound {p : ℝ} (hp : 0.02 ≤ p) :
    464.037842 ≤ quadraticBound vp δ p initial := by
  have h : 155.89 ≤ -6.11 + p * 90 ^ 2 := by linarith
  calc
    464.037842 = (0.02 : ℝ) * (155.89 ^ 2 - 1099.8) := by norm_num
    _ ≤ p * ((-6.11 + p * 90 ^ 2) ^ 2 - 1099.8) :=
      mul_le_mul hp (sub_le_sub_right (pow_le_pow_left₀ (by norm_num) h 2) _)
        (by norm_num) (by linarith)
    _ = quadraticBound vp δ p initial := by
      norm_num [quadraticBound, gap, rel, initial, δ, vp]
      ring

/-- Example 4.2. The entire actuator interval is feasible at the stated
initial point for all equal weights at least 0.02, including 0.1 and 1. -/
theorem initial_interval {p : ℝ} (hp : 0.02 ≤ p) (t : ℝ) :
    let α := penaltyGain (fun _ ↦ p) squareGain
    initial ∈ car.hocbfRegion (output δ) α 2 t ∧
    car.hocbfInputs (output δ) α 2 (t, initial) = Icc (-3.924) 3.924 ∧
    car.bookInputs (output δ) α 2 (t, initial) = Icc (-3.924) 3.924 := by
  have hcap : limit ≤ quadraticBound vp δ p initial :=
    le_trans (by norm_num [limit]) (bound hp)
  refine ⟨(initial_iff _ _).mpr (le_trans (by norm_num) hp), ?_⟩
  rw [show penaltyGain (fun _ ↦ p) squareGain = quadratic p from rfl,
    car, quadratic_inputs, quadratic_book_inputs, min_eq_left hcap]
  norm_num [limit]

theorem example_4_2 (t : ℝ) :
    let α := penaltyGain (fun _ ↦ 0.02) squareGain
    initial ∈ car.hocbfRegion (output δ) α 2 t ∧
    (0 : ℝ) ∈ car.hocbfInputs (output δ) α 2 (t, initial) ∧
    (0 : ℝ) ∈ car.bookInputs (output δ) α 2 (t, initial) := by
  obtain ⟨hinit, hi, hb⟩ := initial_interval (p := 0.02) le_rfl t
  refine ⟨hinit, ?_⟩
  rw [hi, hb]
  norm_num

end

end ACCPenalty
