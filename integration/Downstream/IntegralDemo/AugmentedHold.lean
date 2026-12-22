module

import ILeanSafeAutonomyCBF
import all IntegralDemo.ParameterSearch
import all IntegralDemo.CertifiedRegion
import all IntegralDemo.AugmentedQP
import all IntegralDemo.Horizon
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-! # Sixty complete holds with a fitted classifier

The downstream integrator rests at the boundary. The physical and learned
rows have zero reserve and zero loss. The endpoint input certificate covers
the entire learned core, including states away from the actual trajectory.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem
open IntegralDemo.ParameterSearch IntegralDemo.CertifiedRegion IntegralDemo.AugmentedQP

namespace IntegralDemo.AugmentedHold

noncomputable section

private theorem common {p : ℝ} (hp : 0 ≤ p) (t x : ℝ) (hx : x ∈ C.core plant) :
    ∃ u ∈ C.jointInputs plant x, ∀ j, 0 ≤ O.value p j (t, x) u := by
  have hx' : 0 ≤ x := C.core_subset plant hx ()
  refine ⟨0, ⟨⟨le_rfl, zero_le_one⟩, fun j ↦ ?_⟩, ?_⟩
  · rw [C.inputs_eq_bookInputs plant j Nat.one_pos 0]
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    change 0 ≤ plant.bookValue (id ∘ Prod.snd) gains 1 (0, x) 0
    rw [bookValue_one_autonomous]
    simpa [cbfValue, lieF, lieG, plant, gains] using hx'
  · intro j
    change 0 ≤ totalDerivative plant.timeDrift Prod.snd (t, x) + powerGain p 1 x +
      plant.timeLieG Prod.snd (t, x) 0
    rw [totalDerivative, fderiv_snd, map_zero, powerGain_of_nonneg hx', Real.rpow_one]
    change 0 ≤ (0 : ℝ) + p * x + 0
    simpa using mul_nonneg hp hx'

/-- The search example uses a single step. Keep its clock and plant and
extend only the number of executed holds. -/
def full : Online ℝ ℝ ℝ Unit := { O with steps := 60 }

/-- Every optimal decision at a reachable state applies zero input. The
same constant trajectory works regardless of how the slack is selected. -/
private theorem advance (p : ℝ) : full.SafeAdvance p C (fun _ ↦ {0}) := by
  intro i hi y hy _ z hz
  have he : y = 0 := hy
  subst y
  have hu : z.1 = 0 := (Horizon.augmented p).forced i z hz
  rw [hu]
  refine ⟨fun _ ↦ 0, rfl, (Horizon.retained p 60).2.ode i hi, ⟨?_, ?_⟩,
    Set.mem_singleton _⟩
  · intro j
    refine ⟨0, le_rfl, ?_, ?_⟩
    · rw [zero_mul]
      exact (row p _).ge
    · intro t _
      change O.value p () (_, 0) 0 - 0 * _ ≤ O.value p () (t, 0) 0
      rw [row, row, zero_mul, sub_zero]
  · intro j
    refine ⟨0, le_rfl, ?_, ?_⟩
    · rw [zero_mul]
      exact (joint_zero.2 j).2
    · intro t _
      rw [zero_mul, sub_zero]

theorem certified {p : ℝ} (hp : 0 ≤ p) :
    ∃ r, full.Window p (some C) full.initial r full.steps ∧ full.AugmentedSafety p C r := by
  refine Online.exists_augmented_safe (D := fun _ ↦ {0}) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (advance p) ?_
  · norm_num [full, O, SampledData.Schedule.periodic]
  · exact (solves p).screened
  · change (0 : ℝ) ∈ C.core plant
    rw [C.core_eq_of_order_one plant (fun _ ↦ rfl)]
    exact fun _ ↦ le_rfl
  · exact regular
  · exact Set.mem_singleton _
  · exact fun i _ ↦ common hp (O.τ.tick i)
  · exact isCompact_Icc
  · exact continuous_id.pow 2
  · intro r _
    refine ⟨fun _ _ _ ↦ hp, ?_, ?_⟩
    · intro j i hi t _
      change i < 1 at hi
      obtain rfl : i = 0 := by omega
      exact differentiableAt_snd
    · intro j i hi
      change i + 1 < 1 at hi
      omega

/-- The closed horizon contains 61 decision times. The final optimum is
available for a restart without requiring another executed segment. -/
theorem sixty {p : ℝ} (hp : 0 ≤ p) :
    ∃ r, full.Window p (some C) 0 r 60 ∧
      (∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick 60),
        (∀ j, 0 ≤ O.b j (t, r.x t)) ∧ r.x t ∈ C.core plant) ∧
      ∀ i ≤ 60, (full.augmented p C (O.τ.tick i, r.x (O.τ.tick i))).IsFeasible ∧
        (full.augmented p C (O.τ.tick i, r.x (O.τ.tick i))).HasOptimum := by
  obtain ⟨r, hw, hs⟩ := certified hp
  exact ⟨r, hw, fun t ht ↦ ⟨hs.safe t ht, hs.core t ht⟩,
    fun i hi ↦ ⟨hs.feasible i hi, hs.optimum i hi⟩⟩

end

end IntegralDemo.AugmentedHold
