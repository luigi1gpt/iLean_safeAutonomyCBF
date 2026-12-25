module

import Examples.RACBFPolicy
import Examples.RACBFFullPolicy
import Examples.RACBFOptimal
import Examples.RACBFOptimalRun
import Examples.RACBFVehicle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Road profiles, physical trajectories and optimal witnesses in §6.3.3 -/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples Examples.RACBFFull
open Examples.ACCResistance (table)
open Examples.PACBFForce (start limits onset corrected)

namespace RACBFExecution

noncomputable section

/-- The actual hard rows coincide with the unbounded-plant definition
intersected with the time-dependent physical box at positive speed. -/
theorem nominal (B : ForceBounds) (t : ℝ) (x : ℝ × ℝ) (hv : 0 < x.1) (r q u ν : ℝ) :
    (u, ν) ∈ RACBFACC.hard B t 0 0 x r q ↔
    u ∈ (B.box.atTime t).inputs ∧
      (u, ν) ∈ RACBF.inputs RACBFVehicle.S RACBFVehicle.A RACBFVehicle.D t (x, r, q) := by
  rw [RACBFVehicle.inputs_iff t x r q u ν hv]
  exact and_congr_right fun _ ↦ and_comm

def road (c : ℝ) (hc : 0 < c) : ForceBounds :=
  { limits with
    brake := fun _ ↦ c
    brake_pos := fun _ ↦ hc
    brake_lip := ⟨_, LipschitzWith.const _⟩ }

theorem roads {c : ℝ} (hc : 0 < c) :
    Covers (road c hc) ↔ 1/5 ≤ c := by
  constructor
  · intro h
    have hl := (h 0).1
    norm_num [road, limits, ForceBounds.lower, table] at hl
    linarith
  · intro h t
    norm_num [road, limits, ForceBounds.lower, ForceBounds.upper, table]
    linarith

/-- The costs are minimized at each visited point independently. No
constraint requires an optimizer to coincide with the held command. -/
theorem attained (B : ForceBounds) (h : Covers B) (ω : ℕ → Noise) :
    ∃ (x : ℕ → ℝ × ℝ) (f : ℕ → ℝ → ℝ × ℝ), x 0 = start ∧
      (∀ i < 300, let z := policy i (x i)
        (stages B i (x i)).Feasible z ∧ flow i (x i) z (ω i) (f i) ∧
        f i 0 = x i ∧ f i (1/10) = x (i+1) ∧
        ∀ t ∈ Icc (0 : ℝ) (1/10), good B i z t (f i t) ∧
          ∃ y, (program B (PACBFACC.tick i + t) (f i t)).IsOptimal y) ∧
      ∃ y, (stages B 300 (x 300)).IsOptimal y := by
  obtain ⟨x, f, hx, hh, he⟩ := Program.RobustRun.paths (stages B) policy flow (good B)
    (1/10) (N := 300) (k := 0) (y := start) (all_steps B h 300) ω
  have opt (t : ℝ) (s : ℝ × ℝ) (hp : (program B t s).IsFeasible) :
      ∃ y, (program B t s).IsOptimal y :=
    (RACBFACC.optimum_iff (3/25) (5/1000) (495/1000) B t 4 (9/10) s 3 0
      (by norm_num) (by norm_num)).mpr hp
  refine ⟨x, f, hx, ?_, opt _ _ he⟩
  intro i hi
  have hs := hh i hi
  rw [Nat.zero_add] at hs
  obtain ⟨hz, hf, h₀, h₁, hg⟩ := hs
  exact ⟨hz, hf, h₀, h₁, fun t ht ↦ ⟨hg t ht, opt _ _ ⟨_, (hg t ht).2.2.2.1⟩⟩⟩

theorem four_roads {c : ℝ}
    (hc : c = 35 / 100 ∨ c = 3 / 10 ∨ c = 26 / 100 ∨ c = 23 / 100) :
    ∃ h : 0 < c, let B := road c h
      Program.RobustRun (stages B) policy flow (good B) (1/10) 300 0 start := by
  have hl : 1/5 ≤ c := by rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  have hp : 0 < c := lt_of_lt_of_le (by norm_num) hl
  exact ⟨hp, all_steps _ ((roads hp).mpr hl) 300⟩

/-- At this sample the old maximum brake is admissible and the
next road endpoint rejects it, even if every slack can be chosen again. -/
theorem ramp_limit :
    (RACBFACC.point limits 0 0 0 start 3 0).Feasible (RACBFACC.command start 3 0 onset 0) ∧
    ¬ limits.Holds 0 ACCResistance.step onset ∧
    limits.Holds 0 ACCResistance.step corrected := by
  rw [RACBFACC.command_iff, PACBFForce.holds_iff]
  refine ⟨⟨PACBFForce.onset_allowed, ?_, ?_⟩, ?_, PACBFForce.corrected_allowed⟩
  · norm_num [RACBF.Gap.aux]
  · norm_num [RACBF.Gap.main, start, ACC.rel, ACC.gap, PACBFForce.onset_eq,
      ACCResistance.Model.acceleration, ACCResistance.Model.resistance, Real.sign_of_pos, table]
  · norm_num [PACBFForce.corrected_eq, PACBFForce.onset_eq]

example : Program.RobustRun (RACBFPolicy.stages limits 3) (RACBFPolicy.policy 3)
    RACBFPolicy.flow (RACBFPolicy.good limits 3) (1/10) 300 0 start :=
  RACBFPolicy.all_steps _ PACBFACC.covers_ramp (by norm_num) 300

example : PACBFACC.tick 300 = 30 := by norm_num [PACBFACC.tick]

/-- At the actual initial state a less negative force is feasible and
strictly cheaper. Thus the robust 300-step witness does not implement a
sequence of optimizers of the unmodified instantaneous cost. -/
theorem cheaper :
    let p := program PACBFACC.noisyRoad 0 start
    let z := policy 0 start
    let w := RACBFACC.command start 3 0 (-3000) 0
    p.Feasible z ∧ p.Feasible w ∧ p.cost w < p.cost z ∧ ¬ p.IsOptimal z := by
  dsimp only
  have hz : (program PACBFACC.noisyRoad 0 start).Feasible (policy 0 start) := by
    simpa only [stages, PACBFACC.tick, Nat.cast_zero, zero_div] using
      (all_steps PACBFACC.noisyRoad covers_noisy 1).1
  have hw : (program PACBFACC.noisyRoad 0 start).Feasible
      (RACBFACC.command start 3 0 (-3000) 0) := by
    rw [program, RACBFACC.gained_command_iff, ForceBounds.mem_iff]
    norm_num [PACBFACC.noisyRoad, limits, start, ForceBounds.lower, ForceBounds.upper, table,
      RACBF.Gap.aux, RACBF.Gap.main, ACC.gap, ACC.rel,
      ACCResistance.Model.acceleration, ACCResistance.Model.resistance, Real.sign_of_pos]
  have hl : (program PACBFACC.noisyRoad 0 start).cost
      (RACBFACC.command start 3 0 (-3000) 0) <
      (program PACBFACC.noisyRoad 0 start).cost (policy 0 start) := by
    norm_num [program, policy, force, RACBFACC.gained, RACBFACC.cost, RACBFACC.command,
      PACBFACC.scale, RACBFACC.tracking, ACCResistance.Model.soft, ACCResistance.desired,
      ACCResistance.rate, start, table, ACCResistance.Model.acceleration,
      ACCResistance.Model.resistance, Real.sign_of_pos, max_def]
  exact ⟨hz, hw, hl, fun h ↦ hl.not_ge (h.2 _ hw)⟩

theorem optimal_start : RACBFOptimalRun.Ready (3/25) PACBFACC.noisyRoad 0 (start, 3, 0) := by
  refine ⟨by norm_num [start], ?_, ?_, by norm_num, by norm_num, ?_⟩
  · norm_num [ACC.gap, start, table]
  · norm_num [RACBF.Gap.level, ACC.gap, ACC.rel, start, table]
  · exact (RACBFACC.feasible_iff (3/25) (5/1000) (495/1000) 3 (1/10)
      PACBFACC.noisyRoad 0 4 (9/10) start 3 0).mp ⟨_, cheaper.1⟩

end

end RACBFExecution
