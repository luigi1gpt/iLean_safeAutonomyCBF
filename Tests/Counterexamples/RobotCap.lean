module

import all Tests.Counterexamples.RobotLearning
import all Tests.Counterexamples.RobotHorizon
import Examples.RobotCapWindow
import Examples.RobotCapBounds
import Examples.RobotDiskGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 115. Successful labels can conceal a loss of progress

The learned score fits both starts of counterexample 101. Every optimal
replay has the same terminal loss, even though all sixty QPs succeed.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning
open Examples.RobotDisks Examples.RobotDisks.CapRun

namespace RobotCapCounterexample

noncomputable section

theorem baseline :
    O.Window () none good cruise 60 ∧ O.feedbackLabel () 60 none good 1 60 ∧
    (∀ t ∈ Icc (0 : ℝ) 6, Safe (cruise.x t)) ∧
    cruise.x 6 = axis 10 1.5 ∧ accelerationEnergy cruise = 0 := by
  have hw : O.Window () none good cruise 60 := RobotHorizonCounterexample.solves.window
  refine ⟨hw, hw.label (by decide), safe_cruise, ?_, ?_⟩
  · norm_num [cruise, straight]
  · simp [accelerationEnergy, cruise]

/-- The extra constraints force the loss on every optimal window. -/
theorem loss_iff {k : ℝ} (hk : k ∈ Icc (0 : ℝ) (1 / 3)) {r : Trial State Input}
    (hr : Plays k r) :
    ((r.x 6).1 = 10 ↔ k = 0) ∧ (accelerationEnergy r = 0 ↔ k = 0) ∧
    ((r.x 6).1 < 10 ↔ 0 < k) := by
  rw [terminal hk hr, energy_recorded hk hr]
  refine ⟨endpoint_iff hk, effort_iff hk, ?_⟩
  change X k 60 < 10 ↔ 0 < k
  have hb := x_bound hk 60
  have h : (1 : ℝ) + (60 : ℕ) * (0.15 : ℝ) = 10 := by norm_num
  rw [h] at hb
  rw [lt_iff_le_and_ne, and_iff_right hb, ne_eq, endpoint_iff hk]
  exact ⟨fun hn ↦ lt_of_le_of_ne hk.1 (Ne.symm hn), fun hp ↦ hp.ne'⟩

theorem quarter {r : Trial State Input} (hr : Plays (1 / 4) r) :
    (∀ t ∈ Icc (0 : ℝ) 6, Protected (1 / 4) t (r.x t)) ∧
    (r.x 6).1 ∈ Ioo (5.654796 : ℝ) 5.654797 ∧
    (r.x 6).2.2.2 ∈ Ioo (0.334945 : ℝ) 0.334946 ∧
    accelerationEnergy r ∈ Ioo (0.268002 : ℝ) 0.268003 ∧
    100 * (10 - (r.x 6).1) / 9 ∈ Ioo (48.28 : ℝ) 48.29 := by
  have hk : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 3) := by norm_num
  refine ⟨continuous_safety hk hr, ?_⟩
  rw [terminal hk hr, energy_recorded hk hr]
  exact ⟨bounds.1, bounds.2.1, bounds.2.2, distance_loss⟩

theorem counterexample115 :
    FitsStates id (score (1 / 4)) (O.HasQPPath () 60) {good, bad} ∧
    O.Window () none good cruise 60 ∧ O.feedbackLabel () 60 none good 1 60 ∧
    (∀ t ∈ Icc (0 : ℝ) 6, Safe (cruise.x t)) ∧
    cruise.x 6 = axis 10 1.5 ∧ accelerationEnergy cruise = 0 ∧
    O.feedbackLabel () 60 (some (cap (1 / 4))) good 1 60 ∧
    (∃ r, Plays (1 / 4) r) ∧
    ∀ r, Plays (1 / 4) r →
      (∀ t ∈ Icc (0 : ℝ) 6, Protected (1 / 4) t (r.x t)) ∧
      (r.x 6).1 ∈ Ioo (5.654796 : ℝ) 5.654797 ∧
      (r.x 6).2.2.2 ∈ Ioo (0.334945 : ℝ) 0.334946 ∧
      accelerationEnergy r ∈ Ioo (0.268002 : ℝ) 0.268003 ∧
      100 * (10 - (r.x 6).1) / 9 ∈ Ioo (48.28 : ℝ) 48.29 := by
  obtain ⟨hw, hl, hs, hx, he⟩ := baseline
  exact ⟨RobotLearningCounterexample.fits (by norm_num), hw, hl, hs, hx, he,
    label (by norm_num), (complete (by norm_num)).1, fun _ hr ↦ quarter hr⟩

/-- At slope zero the cruise is retained. The upper admissible boundary
is attained. Above it a complete augmented run is impossible. -/
theorem boundaries :
    Plays 0 cruise ∧ (∃ r, Plays (1 / 3) r) ∧ ¬ ∃ r, Plays (1 / 2) r :=
  ⟨RobotLearningCounterexample.retained.1, (window_iff (by norm_num)).mpr le_rfl,
    (window_iff (by norm_num)).not.mpr (by norm_num)⟩

/-- An arbitrarily small positive loss budget still permits exact
two-start fitting with a positive slope. -/
theorem tuned {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ FitsStates id (score k) (O.HasQPPath () 60) {good, bad} ∧
      (∃ r, Plays k r) ∧ ∀ r, Plays k r →
        (∀ t ∈ Icc (0 : ℝ) 6, Protected k t (r.x t)) ∧
        0 < 10 - (r.x 6).1 ∧ 10 - (r.x 6).1 ≤ ε := by
  let k := min (1 / 3 : ℝ) (ε / 27)
  have hk : 0 < k := lt_min (by norm_num) (by linarith)
  have h : k ∈ Icc (0 : ℝ) (1 / 3) := ⟨hk.le, min_le_left _ _⟩
  refine ⟨k, hk, RobotLearningCounterexample.fits hk, (complete h).1, fun r hr ↦
    ⟨continuous_safety h hr, sub_pos.mpr ((loss_iff h hr).2.2.mpr hk), ?_⟩⟩
  rw [terminal h hr]
  exact loss_budget h (min_le_right _ _)

end
end RobotCapCounterexample
