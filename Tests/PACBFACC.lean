module

import Examples.PACBFPolicy
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum

/-! # Thirty seconds of physical ACC holds under arbitrary bounded noise -/

open Set SafeAutonomyCBF.PACBF Examples
open Examples.PACBFNoise Examples.PACBFACC
open Examples.ACC (gap)
open Examples.ACCResistance (table)

noncomputable section

namespace Tests.PACBFACC

def η := Real.exp (-12)

theorem horizon : tick 300 = 30 := by norm_num [tick]

theorem ramp_run :
    Program.RobustRun (stages PACBFForce.limits η) policy flow
      (good PACBFForce.limits η) (1 / 10) 300 0 PACBFForce.start :=
  all_steps _ covers_ramp _ _

theorem noisy_run :
    Program.RobustRun (stages noisyRoad η) policy flow (good noisyRoad η)
      (1 / 10) 300 0 PACBFForce.start :=
  all_steps _ covers_noisy _ _

/-- Retain the physical ODE, endpoint continuity, the force box evaluated at
absolute time, gap safety at every local time and the final feasible QP. -/
theorem physical_paths (B : ForceBounds) (hb : Covers B) (ω : ℕ → Noise) :
    ∃ (x : ℕ → ℝ × ℝ) (f : ℕ → ℝ → ℝ × ℝ), x 0 = PACBFForce.start ∧
      (∀ i < 300, let u := force i (x i).1
        (stages B η i (x i)).Feasible (policy i (x i)) ∧
        Sol (ω i) (x i) u (f i) ∧ f i 0 = x i ∧ f i (1 / 10) = x (i + 1) ∧
        ∀ t ∈ Icc (0 : ℝ) (1 / 10), (f i t).1 ∈ Icc 3 20 ∧
          0 ≤ gap table.l₀ (f i t) ∧ u ∈ (B.box.atTime (tick i + t)).inputs) ∧
      (stages B η 300 (x 300)).IsFeasible := by
  obtain ⟨x, f, hx, hh, he⟩ := Program.RobustRun.paths (stages B η) policy flow
    (good B η) (1 / 10) (N := 300) (k := 0) (y := PACBFForce.start)
    (all_steps B hb η 300) ω
  refine ⟨x, f, hx, ?_, he⟩
  intro i hi
  have hs := hh i hi
  rw [Nat.zero_add] at hs
  obtain ⟨hz, hf, h₀, h₁, hg⟩ := hs
  exact ⟨hz, hf, h₀, h₁, fun t ht ↦
    ⟨(hg t ht).1, (hg t ht).2.1.1, (hg t ht).2.2.1⟩⟩

end Tests.PACBFACC

end
