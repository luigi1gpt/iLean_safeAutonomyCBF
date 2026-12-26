module

import Examples.RACBFThreshold
import all Tests.Counterexamples.RACBFACC
import all Tests.Counterexamples.RACBFThreshold
import Mathlib.Tactic.NormNum

/-! # Matched ACC gains: exact boundaries, the book's brake and two distinct failures -/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.RACBFBraking Examples.RACBFThreshold
open Examples.RACBFACC (comparison margin command)
open Examples.PACBFACC (noisyRoad)

namespace Tests.RACBFThreshold

noncomputable section

theorem thresholds :
    threshold 0 0 = 4151/29430 ∧ threshold 2 (9/20) = 6101/29430 ∧
    threshold 4 (9/10) = 8051/29430 := by
  norm_num [threshold]

/-- Test the exact coefficient, including its equality case, on an actual box. -/
def AtLimit (ρ σ cd : ℝ) : Prop :=
  ∀ B t, HasBrake B t cd →
    allStates B t ρ σ ∧ strictStates B t ρ σ ∧
    margin (1/10) B t ρ σ (corner ρ) 1 0 = 0 ∧
    (comparison B t ρ σ (corner ρ) 1 0).Feasible (command (corner ρ) 1 0 (B.lower t) 0) ∧
    ∀ z, (comparison B t ρ σ (corner ρ) 1 0).Feasible z → z.1 = (B.lower t, 0)

theorem at_limit {ρ σ cd : ℝ} (hρ : 0 ≤ ρ) (hc : 0 < cd)
    (he : threshold ρ σ = cd) :
    AtLimit ρ σ cd ∧ ∃ B, ∀ t, HasBrake B t cd := by
  subst cd
  constructor
  · intro B t h
    exact ⟨(brake_iff h hρ σ).mpr le_rfl, (strict_brake_iff h hρ σ).mpr le_rfl,
      (critical h).1, (critical h).2, fun _ hz ↦ critical_inputs h hz⟩
  · exact ⟨constant _ hc, constant_brake _ hc⟩

theorem three_limits :
    (AtLimit 0 0 (4151/29430) ∧ ∃ B, ∀ t, HasBrake B t (4151/29430)) ∧
    (AtLimit 2 (9/20) (6101/29430) ∧ ∃ B, ∀ t, HasBrake B t (6101/29430)) ∧
    (AtLimit 4 (9/10) (8051/29430) ∧ ∃ B, ∀ t, HasBrake B t (8051/29430)) :=
  ⟨at_limit le_rfl (by norm_num) thresholds.1,
    at_limit (by norm_num) (by norm_num) thresholds.2.1,
    at_limit (by norm_num) (by norm_num) thresholds.2.2⟩

theorem brake_tests {B : ForceBounds} {t cd : ℝ} (h : HasBrake B t cd) :
    (allStates B t 0 0 ↔ 4151/29430 ≤ cd) ∧
    (allStates B t 2 (9/20) ↔ 6101/29430 ≤ cd) ∧
    (allStates B t 4 (9/10) ↔ 8051/29430 ≤ cd) := by
  rw [brake_iff h le_rfl, brake_iff h (by norm_num : (0 : ℝ) ≤ 2),
    brake_iff h (by norm_num : (0 : ℝ) ≤ 4), thresholds.1, thresholds.2.1, thresholds.2.2]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem road (t : ℝ) :
    allStates noisyRoad t 0 0 ∧ allStates noisyRoad t 2 (9/20) ∧
    ¬ allStates noisyRoad t 4 (9/10) ∧ ¬ strictStates noisyRoad t 4 (9/10) := by
  obtain ⟨h₀, h₁, h₂⟩ := brake_tests (noisy_brake t)
  rw [h₀, h₁, h₂, strict_brake_iff (noisy_brake t) (by norm_num : (0 : ℝ) ≤ 4), thresholds.2.2]
  norm_num

/-- At the upper speed, the full-budget minimizer loses exactly 12821/30000. -/
theorem worst_loss (t : ℝ) :
    margin (1/10) noisyRoad t 4 (9/10) (corner 4) 1 0 = -12821 / 30000 := by
  rw [corner_margin, score_top (noisy_brake t)]
  norm_num

/-- The 30-second path belongs to 128 only. Its first level is negative,
whereas 143 meets all four strict low-level conditions. -/
theorem distinct_examples :
    (∃ y, Examples.RACBFPhysical.Sol y ∧ Examples.RACBFPhysical.Safe y) ∧
    RACBF.Gap.level (1/10) 0
      (Examples.ACC.gap Examples.ACCResistance.table.l₀ Examples.RACBFPhysical.start)
      (Examples.ACC.rel Examples.ACCResistance.table.vp Examples.RACBFPhysical.start) 3 0 = -12/5 ∧
    RACBF.Gap.StrictQualified (1/10) 1 4 203 (-1611/100) 3 (-3/20) ∧
    ¬ (comparison noisyRoad 0 4 (9/10) Counterexamples.RACBFThreshold.x 3 (-3/20)).IsFeasible := by
  have h := Counterexamples.RACBFACC.counterexample128
  refine ⟨h.2.1, h.2.2.1, ?_, Counterexamples.RACBFThreshold.impossible _ _ _ _⟩
  norm_num [RACBF.Gap.StrictQualified, RACBF.Gap.level]

end

end Tests.RACBFThreshold
