module

import Examples.UnknownACC
import Examples.ACCUnits
import Examples.ACCTable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Conditional consistency checks for Fig. 7.2

These implications use Table 4.1 and (7.33). They assume no exact digitized
ordinate, particular controller, simulation code or random seed.
-/

open Set Examples.ACCResistance Examples.UnknownACC
open Examples.ACC (gap)

namespace GapFigureTests

/-- The mass-normalized commanded force is limited to ±3.924 m/s². -/
theorem force_limit (u : ℝ) :
    u ∈ table.system.inputs ↔ |u / table.mass| ≤ 981 / 250 := by
  rw [table.input_iff_forcePerMass, mem_Icc, abs_le]
  norm_num [Model.forcePerMass, table]

/-- Conditional on the plotted value denoting force per unit mass. -/
theorem reading {r u : ℝ} (hr : 5 < |r|) (hu : u ∈ table.system.inputs) :
    r ≠ u / table.mass := by
  rintro rfl
  exact (not_le.mpr hr) (((force_limit u).mp hu).trans (by norm_num))

/-- Both physical initial layers are positive for any admissible σ₂(0).
The first HOCBF level is in [95.89, 99.89]. -/
theorem initial_layers (σ₁ σ₃ u : ℝ) {σ₂ : ℝ} (hs : |σ₂| ≤ 2) :
    gap table.l₀ initial = 90 ∧
    (plant table σ₁ σ₂ σ₃ initial u).2 + gap table.l₀ initial ∈
      Icc (9589 / 100) (9989 / 100) := by
  obtain ⟨hl, hh⟩ := abs_le.mp hs
  norm_num [gap, table, initial, plant, mem_Icc]
  constructor <;> linarith only [hl, hh]

/-- Effective traction is at most 3.924. With positive speed, resistance
strictly decreases the upper bound of 4.124 m/s² on the physical derivative. -/
theorem accel_ceiling {x : ℝ × ℝ} {σ₁ σ₂ σ₃ u : ℝ} (hv : 0 < x.1)
    (h₁ : σ₁ ≤ 1 / 5) (h₃ : σ₃ ∈ Icc (9 / 10) 1) (hu : u ∈ table.system.inputs) :
    (plant table σ₁ σ₂ σ₃ x u).1 < 1031 / 250 := by
  have h₀ : 0 ≤ σ₃ := (by norm_num : (0 : ℝ) ≤ 9 / 10).trans h₃.1
  have ht : σ₃ / table.mass * u ≤ 981 / 250 := by
    calc
      _ = σ₃ * (u / table.mass) := by ring
      _ ≤ σ₃ * (981 / 250) :=
        mul_le_mul_of_nonneg_left (abs_le.mp ((force_limit u).mp hu)).2 h₀
      _ ≤ 981 / 250 := mul_le_of_le_one_left (by norm_num) h₃.2
  have hr := div_pos (table.resistance_pos hv) table.mass_pos
  change σ₁ + σ₃ / table.mass * u - table.resistance x.1 / table.mass < 1031 / 250
  linarith only [h₁, ht, hr]

/-- Physical assumptions needed for the speed plot. Right derivatives allow
force switches. No left derivative or continuity of the input is assumed. -/
structure Run (x : ℝ → ℝ × ℝ) (σ₁ σ₂ σ₃ u : ℝ → ℝ) (T : ℝ) : Prop where
  start : x 0 = initial
  speed : ContinuousOn (fun t ↦ (x t).1) (Icc 0 T)
  right : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s ↦ (x s).1)
    (plant table (σ₁ t) (σ₂ t) (σ₃ t) (x t) (u t)).1 (Ici t) t
  disturbance : ∀ t ∈ Ico 0 T, σ₁ t ≤ 1 / 5
  gain : ∀ t ∈ Ico 0 T, σ₃ t ∈ Icc (9 / 10) 1
  force : ∀ t ∈ Ico 0 T, u t ∈ table.system.inputs

variable {x : ℝ → ℝ × ℝ} {σ₁ σ₂ σ₃ u : ℝ → ℝ} {T : ℝ}

/-- A first contact with this upper envelope would be at strictly positive
speed, so there is no need to postulate positivity along the entire run. -/
theorem Run.envelope (H : Run x σ₁ σ₂ σ₃ u T) :
    ∀ t ∈ Icc 0 T, (x t).1 ≤ 6 + (1031 / 250) * t := by
  intro t ht
  refine image_le_of_deriv_right_lt_deriv_boundary
    (B := fun s ↦ 6 + (1031 / 250) * s) (B' := fun _ ↦ 1031 / 250) H.speed H.right
    (by rw [H.start]; norm_num [initial]) ?_ ?_ ht
  · intro s
    simpa using (((hasDerivAt_id' s).const_mul (1031 / 250)).const_add 6)
  · intro s hs he
    have hv : 0 < (x s).1 := by
      change (x s).1 = 6 + (1031 / 250) * s at he
      linarith only [he, hs.1]
    exact accel_ceiling hv (H.disturbance s hs) (H.gain s hs) (H.force s hs)

/-- At t = 2 s the bound is 14.248 m/s, strictly below 14.25 m/s. -/
theorem Run.two_seconds (H : Run x σ₁ σ₂ σ₃ u T) (ht : 2 ≤ T) :
    (x 2).1 ≤ 1781 / 125 ∧ (x 2).1 < 57 / 4 := by
  have h := H.envelope 2 ⟨by norm_num, ht⟩
  constructor <;> linarith only [h]

end GapFigureTests
