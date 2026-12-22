module

import all Tests.Counterexamples.RobotHorizon
import all Tests.Counterexamples.RobotStationary
import Examples.RobotDiskLearning
import Examples.RobotDiskGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 101. Fitting the labels can still remove all inputs

Compare decisions at the same time and state, using the original effort.
Separately check preservation of whole windows and the stationary trap.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning Examples.RobotDisks
open RobotHorizonCounterexample

namespace RobotLearningCounterexample

noncomputable section

theorem fits {k : ℝ} (hk : 0 < k) :
    FitsStates id (score k) (O.HasQPPath () 60) {good, bad} := by
  rintro x (rfl | hx)
  · exact iff_of_true (by norm_num [score, good, axis]) good_sixty
  · obtain rfl := mem_singleton_iff.mp hx
    refine iff_of_false ?_ bad_no_sixty
    norm_num [score, bad, axis]
    linarith

theorem baseline : (O.problem () (0, good)).IsOptimal (0, 0) := by
  have h := solves.optimal 0 (show 0 < 60 by decide)
  change (O.problem () (O.τ.tick 0, straight (O.τ.tick 0))).IsOptimal (0, 0) at h
  norm_num [tick, straight, good] at h ⊢
  exact h

/-- At the same accepted state, every slope above the threshold loses
feasibility, despite fitting both the 60-call labels exactly. -/
theorem counterexample :
    FitsStates id (score (1/2)) (O.HasQPPath () 60) {good, bad} ∧
    good ∈ (cap (1/2)).core S ∧ O.HasQPPath () 60 good ∧
    (O.problem () (0, good)).IsOptimal (0, 0) ∧
    ¬ (O.augmented () (cap (1/2)) (0, good)).IsFeasible := by
  refine ⟨fits (by norm_num), score_core _, good_sixty, baseline, ?_⟩
  rw [augmented_threshold _ _ (by norm_num)]
  norm_num

theorem strict_loss :
    FitsStates id (score (1/4)) (O.HasQPPath () 60) {good, bad} ∧
    (O.augmented () (cap (1/4)) (0, good)).IsOptimal (!₂[0, -3/8], 0) ∧
    (O.augmented () (cap (1/4)) (0, good)).cost (!₂[0, -3/8], 0) =
      (O.problem () (0, good)).cost (0, 0) + 9 / 64 := by
  refine ⟨fits (by norm_num), ?_, ?_⟩
  · have h := command_optimal 0 (1/4) (by norm_num) (by norm_num)
    have he : command (1/4) = (!₂[0, -3/8], 0) := by norm_num [command]
    rw [he] at h
    exact h
  · change ‖(!₂[0, -3/8] : Input)‖ ^ 2 + 1 * (0 : ℝ) ^ 2 =
      ‖(0 : Input)‖ ^ 2 + 1 * (0 : ℝ) ^ 2 + 9/64
    rw [norm_sq, norm_zero]
    norm_num

theorem keeps_cruise_iff (k : ℝ) (hk : 0 ≤ k) :
    O.Window () (some (cap k)) good cruise 60 ↔ k = 0 := by
  have w : O.Window () none good cruise 60 := solves.window
  rw [w.retained_iff]
  constructor
  · intro h
    have hu := h 0 (by decide)
    rw [w.start] at hu
    have ha := ((cap_good k _).mp hu).2
    change (0 : ℝ) ≤ -(1.5 * k) at ha
    linarith
  · rintro rfl i _
    change (0 : Input) ∈ (cap 0).jointInputs S (straight (O.τ.tick i))
    norm_num [cap_inputs, inputs, score, straight, axis]

theorem retained :
    O.Window () (some (cap 0)) good cruise 60 ∧
    O.feedbackLabel () 60 (some (cap 0)) good 1 60 ∧
    ∀ t ∈ Icc (0 : ℝ) 6, Safe (cruise.x t) := by
  have w := (keeps_cruise_iff 0 le_rfl).mpr rfl
  exact ⟨w, w.label (by decide), safe_cruise⟩

/-- This positive slope classifies all three starts correctly, including
the trapped robot. It does not create progress at that equilibrium. -/
theorem learned_trap :
    FitsStates id (score (1/10)) (O.HasQPPath () 60) {trap, good, bad} ∧
    O.feedbackLabel () 60 (some (cap (1/10))) trap 1 60 ∧
    ∀ (n : ℕ) (r : Trial State Input), O.Window () (some (cap (1/10))) trap r n →
      ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick n), r.x t = trap := by
  have hu : (0 : Input) ∈ (cap (1/10)).jointInputs S trap := by
    norm_num [cap_inputs, inputs, score, trap, axis]
  have hs := RobotStationaryCounterexample.stationary.augment (C := cap (1/10)) hu
  refine ⟨?_, hs.label (by decide), fun _ _ w ↦ hs.fixed w⟩
  rintro x (rfl | hx)
  · exact iff_of_true (by norm_num [score, trap, axis]) RobotStationaryCounterexample.sixty.2
  · exact fits (by norm_num) x hx

end

end RobotLearningCounterexample
